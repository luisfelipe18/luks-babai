// SPDX-License-Identifier: MIT OR Apache-2.0
//! `[HBD §1]` External graph I/O: McKay's `graph6`, `digraph6`, DIMACS, and edge lists.

use crate::graph::{Graph, GraphError};

/// Decodes the McKay `N(n)` vertex-count header used by `graph6` and `digraph6`.
fn decode_mckay_n(bytes: &[u8], format: &'static str) -> Result<(usize, usize), GraphError> {
    let Some(&b0) = bytes.first() else {
        return Err(GraphError::ParseError {
            format,
            message: "empty input".to_owned(),
        });
    };
    if !(63..=126).contains(&b0) {
        return Err(GraphError::ParseError {
            format,
            message: format!("invalid header byte {b0}"),
        });
    }
    if b0 < 126 {
        return Ok(((b0 - 63) as usize, 1));
    }
    if bytes.len() < 4 {
        return Err(GraphError::ParseError {
            format,
            message: "truncated 4-byte vertex count".to_owned(),
        });
    }
    if bytes[1] < 126 {
        for &b in &bytes[1..4] {
            if !(63..=126).contains(&b) {
                return Err(GraphError::ParseError {
                    format,
                    message: format!("invalid vertex count byte {b}"),
                });
            }
        }
        let n = (((bytes[1] - 63) as usize) << 12)
            | (((bytes[2] - 63) as usize) << 6)
            | ((bytes[3] - 63) as usize);
        return Ok((n, 4));
    }
    if bytes.len() < 8 {
        return Err(GraphError::ParseError {
            format,
            message: "truncated 8-byte vertex count".to_owned(),
        });
    }
    let mut n: u64 = 0;
    for &b in &bytes[2..8] {
        if !(63..=126).contains(&b) {
            return Err(GraphError::ParseError {
                format,
                message: format!("invalid vertex count byte {b}"),
            });
        }
        n = (n << 6) | u64::from(b - 63);
    }
    let n_usize = usize::try_from(n).map_err(|_| GraphError::ParseError {
        format,
        message: "vertex count overflows usize".to_owned(),
    })?;
    Ok((n_usize, 8))
}

/// Encodes McKay's `N(n)` vertex-count header.
fn encode_mckay_n(n: usize, out: &mut Vec<u8>) -> Result<(), GraphError> {
    if n <= 62 {
        out.push((n as u8) + 63);
    } else if n <= 258_047 {
        out.push(126);
        out.push(((n >> 12) & 63) as u8 + 63);
        out.push(((n >> 6) & 63) as u8 + 63);
        out.push((n & 63) as u8 + 63);
    } else if (n as u64) <= 68_719_476_735 {
        let n64 = n as u64;
        out.push(126);
        out.push(126);
        for shift in (0..6).rev() {
            out.push(((n64 >> (shift * 6)) & 63) as u8 + 63);
        }
    } else {
        return Err(GraphError::SizeLimit {
            num_vertices: n,
            reason: "exceeds McKay graph6/digraph6 maximum vertex count",
        });
    }
    Ok(())
}

/// `[HBD §1]` Parses an undirected simple graph from Brendan McKay's `graph6` format.
///
/// Strips an optional `>>graph6<<` header and surrounding whitespace.
pub fn from_graph6(input: &str) -> Result<Graph, GraphError> {
    let trimmed = input.trim();
    let payload = trimmed.strip_prefix(">>graph6<<").unwrap_or(trimmed);
    let bytes = payload.as_bytes();
    let (n, offset) = decode_mckay_n(bytes, "graph6")?;
    let data = &bytes[offset..];

    let total_bits =
        n.checked_mul(n.saturating_sub(1))
            .map(|v| v / 2)
            .ok_or(GraphError::SizeLimit {
                num_vertices: n,
                reason: "graph6 pair count overflows usize",
            })?;
    let expected_bytes = total_bits.div_ceil(6);
    if data.len() != expected_bytes {
        return Err(GraphError::ParseError {
            format: "graph6",
            message: format!(
                "expected {expected_bytes} payload bytes for n={n}, got {}",
                data.len()
            ),
        });
    }
    for &b in data {
        if !(63..=126).contains(&b) {
            return Err(GraphError::ParseError {
                format: "graph6",
                message: format!("invalid payload byte {b}"),
            });
        }
    }

    let mut g = Graph::new(n, false)?;
    let mut bit_idx = 0usize;
    for j in 1..n {
        for i in 0..j {
            let byte = data[bit_idx / 6] - 63;
            let shift = 5 - (bit_idx % 6);
            if ((byte >> shift) & 1) != 0 {
                g.add_edge(i as u32, j as u32)?;
            }
            bit_idx += 1;
        }
    }

    // Verify trailing padding bits are zero.
    let pad_bits = expected_bytes * 6 - total_bits;
    if pad_bits > 0 {
        let last = data[expected_bytes - 1] - 63;
        let mask = (1u8 << pad_bits) - 1;
        if (last & mask) != 0 {
            return Err(GraphError::ParseError {
                format: "graph6",
                message: "non-zero trailing padding bits".to_owned(),
            });
        }
    }

    Ok(g)
}

/// `[HBD §1]` Serializes an undirected simple graph to Brendan McKay's `graph6` format.
pub fn to_graph6(graph: &Graph) -> Result<String, GraphError> {
    if graph.is_directed() {
        return Err(GraphError::RequiresUndirected);
    }
    let n = graph.num_vertices();
    let mut out = Vec::new();
    encode_mckay_n(n, &mut out)?;

    let mut cur_byte: u8 = 0;
    let mut bit_pos: u8 = 0;
    for j in 1..n {
        for i in 0..j {
            let bit = u8::from(graph.has_edge(i as u32, j as u32));
            cur_byte = (cur_byte << 1) | bit;
            bit_pos += 1;
            if bit_pos == 6 {
                out.push(cur_byte + 63);
                cur_byte = 0;
                bit_pos = 0;
            }
        }
    }
    if bit_pos > 0 {
        cur_byte <<= 6 - bit_pos;
        out.push(cur_byte + 63);
    }

    Ok(String::from_utf8(out).expect("graph6 bytes are valid printable ASCII"))
}

/// `[HBD §1]` Parses a directed graph from Brendan McKay's `digraph6` format.
///
/// Strips an optional `>>digraph6<<` header and requires the leading `'&'` marker.
pub fn from_digraph6(input: &str) -> Result<Graph, GraphError> {
    let trimmed = input.trim();
    let payload = trimmed.strip_prefix(">>digraph6<<").unwrap_or(trimmed);
    let Some(rest) = payload.strip_prefix('&') else {
        return Err(GraphError::ParseError {
            format: "digraph6",
            message: "missing leading '&' prefix".to_owned(),
        });
    };
    let bytes = rest.as_bytes();
    let (n, offset) = decode_mckay_n(bytes, "digraph6")?;
    let data = &bytes[offset..];

    let total_bits = n.checked_mul(n).ok_or(GraphError::SizeLimit {
        num_vertices: n,
        reason: "digraph6 matrix size overflows usize",
    })?;
    let expected_bytes = total_bits.div_ceil(6);
    if data.len() != expected_bytes {
        return Err(GraphError::ParseError {
            format: "digraph6",
            message: format!(
                "expected {expected_bytes} payload bytes for n={n}, got {}",
                data.len()
            ),
        });
    }
    for &b in data {
        if !(63..=126).contains(&b) {
            return Err(GraphError::ParseError {
                format: "digraph6",
                message: format!("invalid payload byte {b}"),
            });
        }
    }

    let mut g = Graph::new(n, true)?;
    let mut bit_idx = 0usize;
    for i in 0..n {
        for j in 0..n {
            let byte = data[bit_idx / 6] - 63;
            let shift = 5 - (bit_idx % 6);
            if ((byte >> shift) & 1) != 0 {
                g.add_edge(i as u32, j as u32)?;
            }
            bit_idx += 1;
        }
    }

    let pad_bits = expected_bytes * 6 - total_bits;
    if pad_bits > 0 {
        let last = data[expected_bytes - 1] - 63;
        let mask = (1u8 << pad_bits) - 1;
        if (last & mask) != 0 {
            return Err(GraphError::ParseError {
                format: "digraph6",
                message: "non-zero trailing padding bits".to_owned(),
            });
        }
    }

    Ok(g)
}

/// `[HBD §1]` Serializes a directed graph to Brendan McKay's `digraph6` format.
pub fn to_digraph6(graph: &Graph) -> Result<String, GraphError> {
    if !graph.is_directed() {
        return Err(GraphError::RequiresDirected);
    }
    let n = graph.num_vertices();
    let mut out = vec![b'&'];
    encode_mckay_n(n, &mut out)?;

    let mut cur_byte: u8 = 0;
    let mut bit_pos: u8 = 0;
    for i in 0..n {
        for j in 0..n {
            let bit = u8::from(graph.has_edge(i as u32, j as u32));
            cur_byte = (cur_byte << 1) | bit;
            bit_pos += 1;
            if bit_pos == 6 {
                out.push(cur_byte + 63);
                cur_byte = 0;
                bit_pos = 0;
            }
        }
    }
    if bit_pos > 0 {
        cur_byte <<= 6 - bit_pos;
        out.push(cur_byte + 63);
    }

    Ok(String::from_utf8(out).expect("digraph6 bytes are valid printable ASCII"))
}

/// `[HBD §1]` Parses a DIMACS graph file (`p edge <n> <m>`, `e <u> <v>`, optional `n <u> <color>`,
/// `c ...` comments). Vertex indices in DIMACS are 1-based and converted to `0..n`.
pub fn from_dimacs(input: &str, directed: bool) -> Result<Graph, GraphError> {
    let mut graph: Option<Graph> = None;

    for (line_no, raw_line) in input.lines().enumerate() {
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('c') {
            continue;
        }
        let mut parts = line.split_whitespace();
        let Some(tag) = parts.next() else {
            continue;
        };
        match tag {
            "p" => {
                let _kind = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing problem kind", line_no + 1),
                })?;
                let n_str = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing vertex count", line_no + 1),
                })?;
                let n: usize = n_str.parse().map_err(|_| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: invalid vertex count '{n_str}'", line_no + 1),
                })?;
                graph = Some(Graph::new(n, directed)?);
            }
            "e" => {
                let g = graph.as_mut().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: edge line before 'p' header", line_no + 1),
                })?;
                let u_str = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing edge source", line_no + 1),
                })?;
                let v_str = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing edge target", line_no + 1),
                })?;
                let u1: usize = u_str.parse().map_err(|_| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: invalid vertex '{u_str}'", line_no + 1),
                })?;
                let v1: usize = v_str.parse().map_err(|_| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: invalid vertex '{v_str}'", line_no + 1),
                })?;
                if u1 == 0 || v1 == 0 {
                    return Err(GraphError::ParseError {
                        format: "DIMACS",
                        message: format!("line {}: DIMACS vertices must be 1-indexed", line_no + 1),
                    });
                }
                let color: u32 = match parts.next() {
                    Some(c_str) => c_str.parse().map_err(|_| GraphError::ParseError {
                        format: "DIMACS",
                        message: format!("line {}: invalid edge color '{c_str}'", line_no + 1),
                    })?,
                    None => 0,
                };
                g.add_colored_edge((u1 - 1) as u32, (v1 - 1) as u32, color)?;
            }
            "n" => {
                let g = graph.as_mut().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: node color line before 'p' header", line_no + 1),
                })?;
                let u_str = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing vertex id", line_no + 1),
                })?;
                let c_str = parts.next().ok_or_else(|| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: missing vertex color", line_no + 1),
                })?;
                let u1: usize = u_str.parse().map_err(|_| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: invalid vertex '{u_str}'", line_no + 1),
                })?;
                let col: u32 = c_str.parse().map_err(|_| GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: invalid color '{c_str}'", line_no + 1),
                })?;
                if u1 == 0 {
                    return Err(GraphError::ParseError {
                        format: "DIMACS",
                        message: format!("line {}: DIMACS vertices must be 1-indexed", line_no + 1),
                    });
                }
                g.set_vertex_color((u1 - 1) as u32, col)?;
            }
            _ => {
                return Err(GraphError::ParseError {
                    format: "DIMACS",
                    message: format!("line {}: unrecognized directive '{tag}'", line_no + 1),
                });
            }
        }
    }

    graph.ok_or_else(|| GraphError::ParseError {
        format: "DIMACS",
        message: "missing 'p' problem line".to_owned(),
    })
}

/// `[HBD §1]` Convenience wrapper constructing a graph from an edge list.
pub fn from_edge_list(
    num_vertices: usize,
    directed: bool,
    edges: &[(u32, u32)],
) -> Result<Graph, GraphError> {
    Graph::from_edge_list(num_vertices, directed, edges)
}

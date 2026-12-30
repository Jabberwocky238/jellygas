//! Each file is of one layer, and names only what is of layers it is on. The README has the picture.

use std::collections::BTreeMap;
use std::path::Path;

/// The files of each layer, and the layers below it.
const LAYERS: [(&str, &[&str], &[&str]); 8] = [
    ("frame", &["frame"], &[]),
    ("graph", &["op", "graph", "order", "verify"], &["frame"]),
    ("build", &["source", "flow", "build"], &["graph", "frame"]),
    ("opt", &["opt", "expand"], &["graph"]),
    ("backend", &["unit", "lower", "native", "code"], &["graph"]),
    ("stack", &["stack"], &["frame"]),
    ("engine", &["engine", "inbox"], &["frame", "graph", "build", "opt", "backend", "stack"]),
    ("bytecode", &["bytecode", "isa", "instructions", "check", "binary", "text", "eval", "heap", "plain", "program", "steps"], &["frame", "graph", "build", "opt", "backend", "stack", "engine"]),
];

/// The modules a source names, by `use crate::x` or `crate::x::…`, and by `use crate::{x, y}`. Comments do not count.
fn named(source: &str) -> Vec<String> {
    let code: String = source.lines().map(|l| l.split("//").next().unwrap_or("").to_string() + "\n").collect();
    let word = |s: &str| s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>();
    code.split("crate::").skip(1).flat_map(|s| s.strip_prefix('{').map_or_else(|| vec![word(s)], |list| list.split('}').next().unwrap_or("").split(',').map(|x| word(x.trim())).collect())).collect()
}

fn wrong(file: &str, source: &str) -> Vec<String> {
    let layer_of: BTreeMap<&str, &str> = LAYERS.iter().flat_map(|(layer, files, _)| files.iter().map(|f| (*f, *layer))).collect();
    let Some(layer) = layer_of.get(file) else { return vec![format!("{file} is of no layer")] };
    let below = LAYERS.iter().find(|x| x.0 == *layer).expect("a layer").2;
    let mut wrong: Vec<String> =
        named(source).into_iter().filter(|m| layer_of.get(m.as_str()).is_none_or(|l| l != layer && !below.contains(l))).map(|m| format!("{file}, of {layer}, names {m}")).collect();
    if !matches!(*layer, "backend" | "bytecode") && source.lines().any(|l| l.split("//").next().unwrap_or("").contains("mliruno")) {
        wrong.push(format!("{file} names mliruno"));
    }
    wrong
}

#[test]
fn no_file_names_a_layer_it_is_not_on() {
    let mut all = Vec::new();
    for entry in std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("src")).expect("the sources") {
        let path = entry.expect("an entry").path();
        assert!(path.is_file(), "{} is a folder", path.display());
        let name = path.file_stem().and_then(|s| s.to_str()).expect("a name").to_string();
        if name != "lib" {
            all.extend(wrong(&name, &std::fs::read_to_string(&path).expect("a source")));
        }
    }
    assert!(all.is_empty(), "{all:#?}");
}

#[test]
fn a_file_that_does_is_found() {
    assert_eq!(wrong("graph", "use crate::op::V;\nuse crate::frame::Frame;").len(), 0);
    assert_eq!(wrong("graph", "use crate::op::V;\nuse crate::stack::Stack;").len(), 1);
    assert_eq!(wrong("bytecode", "// crate::nothing\nuse crate::{eval, nothing};").len(), 1);
    assert_eq!(wrong("opt", "fn f(x: mliruno::context::Ty) {}").len(), 1);
    assert_eq!(wrong("another", "").len(), 1);
}

use std::fmt::Display;

pub mod full;
pub mod partial;

#[derive(Debug, Eq, PartialEq)]
enum Chirality {
    Left,
    Right,
    Down,
}

impl Display for Chirality {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let direction = match self {
            Chirality::Left => "Left",
            Chirality::Right => "Right",
            Chirality::Down => "Down",
        };
        f.write_str(direction)
    }
}

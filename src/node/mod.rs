use std::fmt::{Debug, Display};

pub mod full;
pub mod partial;

struct EData {
    active: bool,
    pub direction: LateralDirection,
}

impl Display for EData {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let direction = match self.direction {
            LateralDirection::Left => "Left",
            LateralDirection::Right => "Right",
            LateralDirection::Down => "Down",
        };

        write!(
            f,
            "{}",
            direction.to_owned() + if self.active { ", active" } else { "" }
        )
    }
}

impl Debug for EData {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let direction = match self.direction {
            LateralDirection::Left => "Left",
            LateralDirection::Right => "Right",
            LateralDirection::Down => "Down",
        };

        write!(
            f,
            "{}",
            direction.to_owned() + if self.active { ", active" } else { "" }
        )
    }
}

#[derive(Debug, Eq, PartialEq)]
enum LateralDirection {
    Left,
    Right,
    Down,
}

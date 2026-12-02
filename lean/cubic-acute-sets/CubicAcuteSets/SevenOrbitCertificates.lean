module

public import CubicAcuteSets.SevenRootCompletion
public import CubicAcuteSets.SevenActionSoundness

@[expose] public section

namespace CubicAcuteSets

def sevenOrbitPerm0 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm1 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm2 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 6
    | 6 => Fin.ofNat 7 5
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 6
    | 6 => Fin.ofNat 7 5
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm3 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm4 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 2
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 6
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm5 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm6 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm7 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 2
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 6
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm8 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 6
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 0
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 6
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 2
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm9 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 1
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 6
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm10 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 0
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 6
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm11 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 1
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 6
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm12 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 6
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 4
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm13 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 6
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 3
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm14 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 6
    | 6 => Fin.ofNat 7 5
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 6
    | 6 => Fin.ofNat 7 5
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm15 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm16 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm17 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm18 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm19 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm20 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm21 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm22 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 5
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 0
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 5
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 0
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm23 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm24 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm25 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm26 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm27 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm28 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm29 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 0
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 5
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm30 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm31 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 5
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 0
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 5
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 0
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm32 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm33 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 3
    | 3 => Fin.ofNat 7 2
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm34 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm35 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 1
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 4
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm36 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 1
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 4
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 0
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 5
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm37 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm38 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 1
    | 3 => Fin.ofNat 7 4
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 2
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 3
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm39 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm40 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 2
    | 3 => Fin.ofNat 7 3
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm41 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 5
    | 3 => Fin.ofNat 7 0
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 3
    | 1 => Fin.ofNat 7 4
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 1
    | 5 => Fin.ofNat 7 2
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerm42 : CoordPerm 7 where
  toFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 2
    | 1 => Fin.ofNat 7 5
    | 2 => Fin.ofNat 7 4
    | 3 => Fin.ofNat 7 1
    | 4 => Fin.ofNat 7 0
    | 5 => Fin.ofNat 7 3
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  invFun := fun i => match i.val with
    | 0 => Fin.ofNat 7 4
    | 1 => Fin.ofNat 7 3
    | 2 => Fin.ofNat 7 0
    | 3 => Fin.ofNat 7 5
    | 4 => Fin.ofNat 7 2
    | 5 => Fin.ofNat 7 1
    | 6 => Fin.ofNat 7 6
    | _ => Fin.ofNat 7 0
  left_inv := by decide
  right_inv := by decide

def sevenOrbitPerms : List (CoordPerm 7) := [sevenOrbitPerm0, sevenOrbitPerm1, sevenOrbitPerm2, sevenOrbitPerm3, sevenOrbitPerm4, sevenOrbitPerm5, sevenOrbitPerm6, sevenOrbitPerm7, sevenOrbitPerm8, sevenOrbitPerm9, sevenOrbitPerm10, sevenOrbitPerm11, sevenOrbitPerm12, sevenOrbitPerm13, sevenOrbitPerm14, sevenOrbitPerm15, sevenOrbitPerm16, sevenOrbitPerm17, sevenOrbitPerm18, sevenOrbitPerm19, sevenOrbitPerm20, sevenOrbitPerm21, sevenOrbitPerm22, sevenOrbitPerm23, sevenOrbitPerm24, sevenOrbitPerm25, sevenOrbitPerm26, sevenOrbitPerm27, sevenOrbitPerm28, sevenOrbitPerm29, sevenOrbitPerm30, sevenOrbitPerm31, sevenOrbitPerm32, sevenOrbitPerm33, sevenOrbitPerm34, sevenOrbitPerm35, sevenOrbitPerm36, sevenOrbitPerm37, sevenOrbitPerm38, sevenOrbitPerm39, sevenOrbitPerm40, sevenOrbitPerm41, sevenOrbitPerm42]
def sevenOrbitPerm (i : Nat) : CoordPerm 7 := sevenOrbitPerms.getD i sevenOrbitPerm0

def sevenRootCompletionMasks : List (List Nat) :=
  root7Expected.map fun e => root7Base e.1 ++ e.2

def sevenRootRepresentativeMasks (rep : Nat) : List Nat :=
  if rep = 0 then sevenMasks 0 else sevenMasks 1

structure SevenRootHyperCert where
  source : Nat
  rep : Nat
  anchor : Nat
  perm : Nat
  deriving DecidableEq, Repr

structure SevenTranslationCert where
  rep : Nat
  shift : Nat
  witness : Nat
  perm : Nat
  deriving DecidableEq, Repr

def sevenRootHyperCerts : List SevenRootHyperCert := [
  ⟨0, 0, 0, 0⟩,
  ⟨1, 0, 0, 1⟩,
  ⟨2, 1, 0, 0⟩,
  ⟨3, 1, 7, 0⟩,
  ⟨4, 1, 25, 0⟩,
  ⟨5, 1, 25, 2⟩,
  ⟨6, 1, 42, 0⟩,
  ⟨7, 1, 42, 3⟩,
  ⟨8, 1, 42, 4⟩,
  ⟨9, 1, 42, 0⟩,
  ⟨10, 1, 42, 3⟩,
  ⟨11, 1, 42, 4⟩,
  ⟨12, 1, 42, 5⟩,
  ⟨13, 1, 42, 6⟩,
  ⟨14, 1, 42, 7⟩,
  ⟨15, 1, 75, 8⟩,
  ⟨16, 1, 42, 9⟩,
  ⟨17, 1, 75, 10⟩,
  ⟨18, 1, 42, 11⟩,
  ⟨19, 1, 42, 12⟩,
  ⟨20, 1, 42, 13⟩,
  ⟨21, 1, 42, 14⟩,
  ⟨22, 1, 42, 2⟩
]

def sevenRootHyperCertCheck (c : SevenRootHyperCert) : Bool :=
  let xs := sevenRootCompletionMasks.getD c.source []
  decide ((xs.map (sevenActionMask (sevenOrbitPerm c.perm) c.anchor)).Perm
    (sevenRootRepresentativeMasks c.rep))

def sevenRootHyperCertChecks : List Bool :=
  sevenRootHyperCerts.map sevenRootHyperCertCheck

def sevenTranslationCerts : List SevenTranslationCert := [
  ⟨0, 0, 0, 0⟩,
  ⟨0, 1, 9, 0⟩,
  ⟨0, 2, 10, 0⟩,
  ⟨0, 3, 0, 15⟩,
  ⟨0, 4, 23, 0⟩,
  ⟨0, 5, 25, 0⟩,
  ⟨0, 6, 26, 0⟩,
  ⟨0, 7, 23, 15⟩,
  ⟨0, 8, 23, 16⟩,
  ⟨0, 9, 25, 16⟩,
  ⟨0, 10, 26, 16⟩,
  ⟨0, 11, 23, 17⟩,
  ⟨0, 12, 11, 0⟩,
  ⟨0, 13, 3, 0⟩,
  ⟨0, 14, 22, 0⟩,
  ⟨0, 15, 11, 15⟩,
  ⟨0, 16, 23, 18⟩,
  ⟨0, 17, 25, 18⟩,
  ⟨0, 18, 26, 18⟩,
  ⟨0, 19, 23, 19⟩,
  ⟨0, 20, 48, 0⟩,
  ⟨0, 21, 53, 0⟩,
  ⟨0, 22, 54, 0⟩,
  ⟨0, 23, 48, 15⟩,
  ⟨0, 24, 55, 0⟩,
  ⟨0, 25, 49, 0⟩,
  ⟨0, 26, 62, 0⟩,
  ⟨0, 27, 55, 15⟩,
  ⟨0, 28, 44, 0⟩,
  ⟨0, 29, 42, 0⟩,
  ⟨0, 30, 47, 0⟩,
  ⟨0, 31, 44, 15⟩,
  ⟨0, 32, 23, 20⟩,
  ⟨0, 33, 25, 20⟩,
  ⟨0, 34, 26, 20⟩,
  ⟨0, 35, 23, 21⟩,
  ⟨0, 36, 55, 16⟩,
  ⟨0, 37, 49, 16⟩,
  ⟨0, 38, 62, 16⟩,
  ⟨0, 39, 55, 17⟩,
  ⟨0, 40, 48, 16⟩,
  ⟨0, 41, 53, 16⟩,
  ⟨0, 42, 54, 16⟩,
  ⟨0, 43, 48, 17⟩,
  ⟨0, 44, 44, 16⟩,
  ⟨0, 45, 42, 16⟩,
  ⟨0, 46, 47, 16⟩,
  ⟨0, 47, 44, 17⟩,
  ⟨0, 48, 11, 18⟩,
  ⟨0, 49, 3, 18⟩,
  ⟨0, 50, 22, 18⟩,
  ⟨0, 51, 11, 19⟩,
  ⟨0, 52, 44, 18⟩,
  ⟨0, 53, 42, 18⟩,
  ⟨0, 54, 47, 18⟩,
  ⟨0, 55, 44, 19⟩,
  ⟨0, 56, 44, 20⟩,
  ⟨0, 57, 42, 20⟩,
  ⟨0, 58, 47, 20⟩,
  ⟨0, 59, 44, 21⟩,
  ⟨0, 60, 15, 0⟩,
  ⟨0, 61, 19, 0⟩,
  ⟨0, 62, 6, 0⟩,
  ⟨0, 63, 15, 15⟩,
  ⟨0, 64, 56, 0⟩,
  ⟨0, 65, 50, 0⟩,
  ⟨0, 66, 61, 0⟩,
  ⟨0, 67, 56, 15⟩,
  ⟨0, 68, 45, 0⟩,
  ⟨0, 69, 43, 0⟩,
  ⟨0, 70, 46, 0⟩,
  ⟨0, 71, 45, 15⟩,
  ⟨0, 72, 45, 16⟩,
  ⟨0, 73, 43, 16⟩,
  ⟨0, 74, 46, 16⟩,
  ⟨0, 75, 45, 17⟩,
  ⟨0, 76, 58, 0⟩,
  ⟨0, 77, 59, 0⟩,
  ⟨0, 78, 52, 0⟩,
  ⟨0, 79, 58, 15⟩,
  ⟨0, 80, 45, 18⟩,
  ⟨0, 81, 43, 18⟩,
  ⟨0, 82, 46, 18⟩,
  ⟨0, 83, 45, 19⟩,
  ⟨0, 84, 12, 0⟩,
  ⟨0, 85, 4, 0⟩,
  ⟨0, 86, 21, 0⟩,
  ⟨0, 87, 12, 15⟩,
  ⟨0, 88, 16, 0⟩,
  ⟨0, 89, 20, 0⟩,
  ⟨0, 90, 5, 0⟩,
  ⟨0, 91, 16, 15⟩,
  ⟨0, 92, 27, 0⟩,
  ⟨0, 93, 30, 0⟩,
  ⟨0, 94, 24, 0⟩,
  ⟨0, 95, 27, 15⟩,
  ⟨0, 96, 45, 20⟩,
  ⟨0, 97, 43, 20⟩,
  ⟨0, 98, 46, 20⟩,
  ⟨0, 99, 45, 21⟩,
  ⟨0, 100, 16, 16⟩,
  ⟨0, 101, 20, 16⟩,
  ⟨0, 102, 5, 16⟩,
  ⟨0, 103, 16, 17⟩,
  ⟨0, 104, 12, 16⟩,
  ⟨0, 105, 4, 16⟩,
  ⟨0, 106, 21, 16⟩,
  ⟨0, 107, 12, 17⟩,
  ⟨0, 108, 27, 16⟩,
  ⟨0, 109, 30, 16⟩,
  ⟨0, 110, 24, 16⟩,
  ⟨0, 111, 27, 17⟩,
  ⟨0, 112, 58, 18⟩,
  ⟨0, 113, 59, 18⟩,
  ⟨0, 114, 52, 18⟩,
  ⟨0, 115, 58, 19⟩,
  ⟨0, 116, 27, 18⟩,
  ⟨0, 117, 30, 18⟩,
  ⟨0, 118, 24, 18⟩,
  ⟨0, 119, 27, 19⟩,
  ⟨0, 120, 27, 20⟩,
  ⟨0, 121, 30, 20⟩,
  ⟨0, 122, 24, 20⟩,
  ⟨0, 123, 27, 21⟩,
  ⟨0, 124, 57, 0⟩,
  ⟨0, 125, 51, 0⟩,
  ⟨0, 126, 60, 0⟩,
  ⟨0, 127, 57, 15⟩,
  ⟨1, 0, 1, 0⟩,
  ⟨1, 1, 34, 22⟩,
  ⟨1, 2, 34, 23⟩,
  ⟨1, 3, 17, 0⟩,
  ⟨1, 4, 18, 0⟩,
  ⟨1, 5, 14, 0⟩,
  ⟨1, 6, 14, 24⟩,
  ⟨1, 7, 2, 0⟩,
  ⟨1, 8, 34, 25⟩,
  ⟨1, 9, 17, 26⟩,
  ⟨1, 10, 17, 27⟩,
  ⟨1, 11, 35, 0⟩,
  ⟨1, 12, 36, 0⟩,
  ⟨1, 13, 34, 0⟩,
  ⟨1, 14, 34, 24⟩,
  ⟨1, 15, 17, 28⟩,
  ⟨1, 16, 18, 26⟩,
  ⟨1, 17, 14, 26⟩,
  ⟨1, 18, 36, 26⟩,
  ⟨1, 19, 34, 26⟩,
  ⟨1, 20, 28, 22⟩,
  ⟨1, 21, 37, 0⟩,
  ⟨1, 22, 18, 28⟩,
  ⟨1, 23, 14, 28⟩,
  ⟨1, 24, 14, 25⟩,
  ⟨1, 25, 2, 29⟩,
  ⟨1, 26, 34, 30⟩,
  ⟨1, 27, 17, 29⟩,
  ⟨1, 28, 18, 29⟩,
  ⟨1, 29, 14, 29⟩,
  ⟨1, 30, 1, 29⟩,
  ⟨1, 31, 34, 31⟩,
  ⟨1, 32, 18, 27⟩,
  ⟨1, 33, 36, 27⟩,
  ⟨1, 34, 14, 32⟩,
  ⟨1, 35, 34, 27⟩,
  ⟨1, 36, 28, 23⟩,
  ⟨1, 37, 18, 33⟩,
  ⟨1, 38, 37, 24⟩,
  ⟨1, 39, 14, 33⟩,
  ⟨1, 40, 14, 34⟩,
  ⟨1, 41, 34, 35⟩,
  ⟨1, 42, 2, 36⟩,
  ⟨1, 43, 17, 36⟩,
  ⟨1, 44, 18, 36⟩,
  ⟨1, 45, 1, 36⟩,
  ⟨1, 46, 14, 36⟩,
  ⟨1, 47, 34, 37⟩,
  ⟨1, 48, 28, 25⟩,
  ⟨1, 49, 18, 38⟩,
  ⟨1, 50, 18, 39⟩,
  ⟨1, 51, 1, 39⟩,
  ⟨1, 52, 31, 0⟩,
  ⟨1, 53, 28, 0⟩,
  ⟨1, 54, 28, 24⟩,
  ⟨1, 55, 18, 40⟩,
  ⟨1, 56, 37, 25⟩,
  ⟨1, 57, 14, 38⟩,
  ⟨1, 58, 14, 39⟩,
  ⟨1, 59, 34, 41⟩,
  ⟨1, 60, 28, 30⟩,
  ⟨1, 61, 18, 42⟩,
  ⟨1, 62, 18, 41⟩,
  ⟨1, 63, 36, 41⟩,
  ⟨1, 64, 38, 0⟩,
  ⟨1, 65, 29, 22⟩,
  ⟨1, 66, 29, 23⟩,
  ⟨1, 67, 33, 0⟩,
  ⟨1, 68, 41, 0⟩,
  ⟨1, 69, 40, 0⟩,
  ⟨1, 70, 40, 24⟩,
  ⟨1, 71, 39, 0⟩,
  ⟨1, 72, 29, 25⟩,
  ⟨1, 73, 33, 26⟩,
  ⟨1, 74, 33, 27⟩,
  ⟨1, 75, 8, 0⟩,
  ⟨1, 76, 32, 0⟩,
  ⟨1, 77, 29, 0⟩,
  ⟨1, 78, 29, 24⟩,
  ⟨1, 79, 33, 28⟩,
  ⟨1, 80, 41, 26⟩,
  ⟨1, 81, 40, 26⟩,
  ⟨1, 82, 32, 26⟩,
  ⟨1, 83, 29, 26⟩,
  ⟨1, 84, 13, 22⟩,
  ⟨1, 85, 63, 0⟩,
  ⟨1, 86, 41, 28⟩,
  ⟨1, 87, 40, 28⟩,
  ⟨1, 88, 40, 25⟩,
  ⟨1, 89, 39, 29⟩,
  ⟨1, 90, 29, 30⟩,
  ⟨1, 91, 33, 29⟩,
  ⟨1, 92, 41, 29⟩,
  ⟨1, 93, 40, 29⟩,
  ⟨1, 94, 38, 29⟩,
  ⟨1, 95, 29, 31⟩,
  ⟨1, 96, 41, 27⟩,
  ⟨1, 97, 32, 27⟩,
  ⟨1, 98, 40, 32⟩,
  ⟨1, 99, 29, 27⟩,
  ⟨1, 100, 13, 23⟩,
  ⟨1, 101, 41, 33⟩,
  ⟨1, 102, 63, 24⟩,
  ⟨1, 103, 40, 33⟩,
  ⟨1, 104, 40, 34⟩,
  ⟨1, 105, 29, 35⟩,
  ⟨1, 106, 39, 36⟩,
  ⟨1, 107, 33, 36⟩,
  ⟨1, 108, 41, 36⟩,
  ⟨1, 109, 38, 36⟩,
  ⟨1, 110, 40, 36⟩,
  ⟨1, 111, 29, 37⟩,
  ⟨1, 112, 13, 25⟩,
  ⟨1, 113, 41, 38⟩,
  ⟨1, 114, 41, 39⟩,
  ⟨1, 115, 38, 39⟩,
  ⟨1, 116, 7, 0⟩,
  ⟨1, 117, 13, 0⟩,
  ⟨1, 118, 13, 24⟩,
  ⟨1, 119, 41, 40⟩,
  ⟨1, 120, 63, 25⟩,
  ⟨1, 121, 40, 38⟩,
  ⟨1, 122, 40, 39⟩,
  ⟨1, 123, 29, 41⟩,
  ⟨1, 124, 13, 30⟩,
  ⟨1, 125, 41, 42⟩,
  ⟨1, 126, 41, 41⟩,
  ⟨1, 127, 32, 41⟩
]

def sevenTranslationSourceMasks (rep shift : Nat) : List Nat :=
  (sevenRootRepresentativeMasks rep).map fun x => x ^^^ shift

def sevenTranslationCertCheck (c : SevenTranslationCert) : Bool :=
  let target := sevenMasks (Fin.ofNat 64 c.witness)
  decide (((sevenTranslationSourceMasks c.rep c.shift).map
    (sevenActionMask (sevenOrbitPerm c.perm) 0)).Perm target)

def sevenTranslationCertChecks : List Bool :=
  sevenTranslationCerts.map sevenTranslationCertCheck

theorem sevenRootHyperChunk0 :
    (sevenRootHyperCertChecks.drop 0).take 4 = [true, true, true, true] := by decide

theorem sevenRootHyperChunk1 :
    (sevenRootHyperCertChecks.drop 4).take 4 = [true, true, true, true] := by decide

theorem sevenRootHyperChunk2 :
    (sevenRootHyperCertChecks.drop 8).take 4 = [true, true, true, true] := by decide

theorem sevenRootHyperChunk3 :
    (sevenRootHyperCertChecks.drop 12).take 4 = [true, true, true, true] := by decide

theorem sevenRootHyperChunk4 :
    (sevenRootHyperCertChecks.drop 16).take 4 = [true, true, true, true] := by decide

theorem sevenRootHyperChunk5 :
    (sevenRootHyperCertChecks.drop 20).take 3 = [true, true, true] := by decide

theorem sevenTranslationChunk0 :
    (sevenTranslationCertChecks.drop 0).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk1 :
    (sevenTranslationCertChecks.drop 8).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk2 :
    (sevenTranslationCertChecks.drop 16).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk3 :
    (sevenTranslationCertChecks.drop 24).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk4 :
    (sevenTranslationCertChecks.drop 32).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk5 :
    (sevenTranslationCertChecks.drop 40).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk6 :
    (sevenTranslationCertChecks.drop 48).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk7 :
    (sevenTranslationCertChecks.drop 56).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk8 :
    (sevenTranslationCertChecks.drop 64).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk9 :
    (sevenTranslationCertChecks.drop 72).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk10 :
    (sevenTranslationCertChecks.drop 80).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk11 :
    (sevenTranslationCertChecks.drop 88).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk12 :
    (sevenTranslationCertChecks.drop 96).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk13 :
    (sevenTranslationCertChecks.drop 104).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk14 :
    (sevenTranslationCertChecks.drop 112).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk15 :
    (sevenTranslationCertChecks.drop 120).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk16 :
    (sevenTranslationCertChecks.drop 128).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk17 :
    (sevenTranslationCertChecks.drop 136).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk18 :
    (sevenTranslationCertChecks.drop 144).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk19 :
    (sevenTranslationCertChecks.drop 152).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk20 :
    (sevenTranslationCertChecks.drop 160).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk21 :
    (sevenTranslationCertChecks.drop 168).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk22 :
    (sevenTranslationCertChecks.drop 176).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk23 :
    (sevenTranslationCertChecks.drop 184).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk24 :
    (sevenTranslationCertChecks.drop 192).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk25 :
    (sevenTranslationCertChecks.drop 200).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk26 :
    (sevenTranslationCertChecks.drop 208).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk27 :
    (sevenTranslationCertChecks.drop 216).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk28 :
    (sevenTranslationCertChecks.drop 224).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk29 :
    (sevenTranslationCertChecks.drop 232).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk30 :
    (sevenTranslationCertChecks.drop 240).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenTranslationChunk31 :
    (sevenTranslationCertChecks.drop 248).take 8 = [true, true, true, true, true, true, true, true] := by decide

theorem sevenRootHyperCerts_count : sevenRootHyperCerts.length = 23 := by decide +kernel
theorem sevenRootHyperCerts_source_coverage :
    sevenRootHyperCerts.map (fun c => c.source) = List.range 23 := by decide +kernel
theorem sevenTranslationCerts_count : sevenTranslationCerts.length = 256 := by decide +kernel
theorem sevenTranslationCerts_coverage :
    sevenTranslationCerts.map (fun c => (c.rep, c.shift)) =
      (List.range 2).flatMap fun rep => (List.range 128).map fun shift => (rep, shift) := by decide +kernel

theorem sevenRootHyperCertCheck_sound (c : SevenRootHyperCert)
    (h : sevenRootHyperCertCheck c = true) :
    HyperEquiv ((sevenRootCompletionMasks.getD c.source []).map (ofMask 7))
      ((sevenRootRepresentativeMasks c.rep).map (ofMask 7)) := by
  apply sevenHyper_mask_perm_sound (sevenOrbitPerm c.perm) c.anchor
  exact of_decide_eq_true h

theorem sevenTranslationCertCheck_sound (c : SevenTranslationCert)
    (h : sevenTranslationCertCheck c = true) :
    CoordEquiv ((sevenTranslationSourceMasks c.rep c.shift).map (ofMask 7))
      ((sevenMasks (Fin.ofNat 64 c.witness)).map (ofMask 7)) := by
  apply sevenCoord_mask_perm_sound (sevenOrbitPerm c.perm)
  exact of_decide_eq_true h

theorem sevenRootHyperCertChecks_all : sevenRootHyperCertChecks.all id = true := by decide +kernel
theorem sevenTranslationCertChecks_all : sevenTranslationCertChecks.all id = true := by decide +kernel

theorem sevenRootHyperCerts_sound (c : SevenRootHyperCert)
    (hc : c ∈ sevenRootHyperCerts) :
    HyperEquiv ((sevenRootCompletionMasks.getD c.source []).map (ofMask 7))
      ((sevenRootRepresentativeMasks c.rep).map (ofMask 7)) := by
  apply sevenRootHyperCertCheck_sound c
  have hmem : sevenRootHyperCertCheck c ∈ sevenRootHyperCertChecks :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  have hall := List.all_eq_true.mp sevenRootHyperCertChecks_all
  exact hall (sevenRootHyperCertCheck c) hmem

theorem sevenTranslationCerts_sound (c : SevenTranslationCert)
    (hc : c ∈ sevenTranslationCerts) :
    CoordEquiv ((sevenTranslationSourceMasks c.rep c.shift).map (ofMask 7))
      ((sevenMasks (Fin.ofNat 64 c.witness)).map (ofMask 7)) := by
  apply sevenTranslationCertCheck_sound c
  have hmem : sevenTranslationCertCheck c ∈ sevenTranslationCertChecks :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  have hall := List.all_eq_true.mp sevenTranslationCertChecks_all
  exact hall (sevenTranslationCertCheck c) hmem

#print axioms sevenRootHyperCertChecks_all
#print axioms sevenTranslationCertChecks_all
#print axioms sevenRootHyperCerts_sound
#print axioms sevenTranslationCerts_sound

end CubicAcuteSets

end

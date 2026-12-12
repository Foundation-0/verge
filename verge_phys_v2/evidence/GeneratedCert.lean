import Init

namespace VergePhys
set_option maxHeartbeats 4000000

theorem top_energy (X0 X1 X2 h x0 x1 x2 : Int) :
    (0 : Int) < 4 ∧
    (4 * X0 * X0 + 8 * X1 * X1 + 16 * X2 * X2 + (-4) * x0 * x0 + (-8) * x1 * x1 + (-16) * x2 * x2) =
      (1 * X0 + 1 * x0) * (4 * X0 + (-2) * X1 * X2 * h + (-2) * X1 * h * x2 + (-2) * X2 * h * x1 + (-2) * h * x1 * x2 + (-4) * x0) +
      (2 * X1 + 2 * x1) * (3 * X0 * X2 * h + 3 * X0 * h * x2 + 4 * X1 + 3 * X2 * h * x0 + 3 * h * x0 * x2 + (-4) * x1) +
      (4 * X2 + 4 * x2) * ((-1) * X0 * X1 * h + (-1) * X0 * h * x1 + (-1) * X1 * h * x0 + 4 * X2 + (-1) * h * x0 * x1 + (-4) * x2) := by
  constructor
  · decide
  · grobner

theorem top_casimir (X0 X1 X2 h x0 x1 x2 : Int) :
    (0 : Int) < 4 ∧
    (4 * X0 * X0 + 4 * X1 * X1 + 4 * X2 * X2 + (-4) * x0 * x0 + (-4) * x1 * x1 + (-4) * x2 * x2) =
      (1 * X0 + 1 * x0) * (4 * X0 + (-2) * X1 * X2 * h + (-2) * X1 * h * x2 + (-2) * X2 * h * x1 + (-2) * h * x1 * x2 + (-4) * x0) +
      (1 * X1 + 1 * x1) * (3 * X0 * X2 * h + 3 * X0 * h * x2 + 4 * X1 + 3 * X2 * h * x0 + 3 * h * x0 * x2 + (-4) * x1) +
      (1 * X2 + 1 * x2) * ((-1) * X0 * X1 * h + (-1) * X0 * h * x1 + (-1) * X1 * h * x0 + 4 * X2 + (-1) * h * x0 * x1 + (-4) * x2) := by
  constructor
  · decide
  · grobner

theorem orbit_energy (U0 U1 U2 X0 X1 X2 h u0 u1 u2 x0 x1 x2 : Int) :
    (0 : Int) < 2 ∧
    (2 * U0 * U0 + 2 * U1 * U1 + 2 * U2 * U2 + 4 * X0 * X0 + 2 * X0 * X0 * X0 * X0 + 4 * X0 * X0 * X1 * X1 + 4 * X0 * X0 * X2 * X2 + 4 * X1 * X1 + 2 * X1 * X1 * X1 * X1 + 4 * X1 * X1 * X2 * X2 + 4 * X2 * X2 + 2 * X2 * X2 * X2 * X2 + (-2) * u0 * u0 + (-2) * u1 * u1 + (-2) * u2 * u2 + (-4) * x0 * x0 + (-2) * x0 * x0 * x0 * x0 + (-4) * x0 * x0 * x1 * x1 + (-4) * x0 * x0 * x2 * x2 + (-4) * x1 * x1 + (-2) * x1 * x1 * x1 * x1 + (-4) * x1 * x1 * x2 * x2 + (-4) * x2 * x2 + (-2) * x2 * x2 * x2 * x2) =
      (2 * X0 + 1 * X0 * X0 * X0 + 1 * X0 * X0 * x0 + 1 * X0 * X1 * X1 + 1 * X0 * X2 * X2 + 1 * X0 * x0 * x0 + 1 * X0 * x1 * x1 + 1 * X0 * x2 * x2 + 1 * X1 * X1 * x0 + 1 * X2 * X2 * x0 + 2 * x0 + 1 * x0 * x0 * x0 + 1 * x0 * x1 * x1 + 1 * x0 * x2 * x2) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      (1 * X0 * X0 * X1 + 1 * X0 * X0 * x1 + 2 * X1 + 1 * X1 * X1 * X1 + 1 * X1 * X1 * x1 + 1 * X1 * X2 * X2 + 1 * X1 * x0 * x0 + 1 * X1 * x1 * x1 + 1 * X1 * x2 * x2 + 1 * X2 * X2 * x1 + 1 * x0 * x0 * x1 + 2 * x1 + 1 * x1 * x1 * x1 + 1 * x1 * x2 * x2) * ((-1) * U1 * h + 2 * X1 + (-1) * h * u1 + (-2) * x1) +
      (1 * X0 * X0 * X2 + 1 * X0 * X0 * x2 + 1 * X1 * X1 * X2 + 1 * X1 * X1 * x2 + 2 * X2 + 1 * X2 * X2 * X2 + 1 * X2 * X2 * x2 + 1 * X2 * x0 * x0 + 1 * X2 * x1 * x1 + 1 * X2 * x2 * x2 + 1 * x0 * x0 * x2 + 1 * x1 * x1 * x2 + 2 * x2 + 1 * x2 * x2 * x2) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) +
      (1 * U0 + 1 * u0) * (2 * U0 + 1 * X0 * X0 * X0 * h + 1 * X0 * X0 * h * x0 + 1 * X0 * X1 * X1 * h + 1 * X0 * X2 * X2 * h + 2 * X0 * h + 1 * X0 * h * x0 * x0 + 1 * X0 * h * x1 * x1 + 1 * X0 * h * x2 * x2 + 1 * X1 * X1 * h * x0 + 1 * X2 * X2 * h * x0 + 2 * h * x0 + 1 * h * x0 * x0 * x0 + 1 * h * x0 * x1 * x1 + 1 * h * x0 * x2 * x2 + (-2) * u0) +
      (1 * U1 + 1 * u1) * (2 * U1 + 1 * X0 * X0 * X1 * h + 1 * X0 * X0 * h * x1 + 1 * X1 * X1 * X1 * h + 1 * X1 * X1 * h * x1 + 1 * X1 * X2 * X2 * h + 2 * X1 * h + 1 * X1 * h * x0 * x0 + 1 * X1 * h * x1 * x1 + 1 * X1 * h * x2 * x2 + 1 * X2 * X2 * h * x1 + 1 * h * x0 * x0 * x1 + 2 * h * x1 + 1 * h * x1 * x1 * x1 + 1 * h * x1 * x2 * x2 + (-2) * u1) +
      (1 * U2 + 1 * u2) * (2 * U2 + 1 * X0 * X0 * X2 * h + 1 * X0 * X0 * h * x2 + 1 * X1 * X1 * X2 * h + 1 * X1 * X1 * h * x2 + 1 * X2 * X2 * X2 * h + 1 * X2 * X2 * h * x2 + 2 * X2 * h + 1 * X2 * h * x0 * x0 + 1 * X2 * h * x1 * x1 + 1 * X2 * h * x2 * x2 + 1 * h * x0 * x0 * x2 + 1 * h * x1 * x1 * x2 + 2 * h * x2 + 1 * h * x2 * x2 * x2 + (-2) * u2) := by
  constructor
  · decide
  · grobner

theorem orbit_L0 (U1 U2 X0 X1 X2 h u1 u2 x0 x1 x2 : Int) :
    (0 : Int) < 2 ∧
    ((-4) * U1 * X2 + 4 * U2 * X1 + 4 * u1 * x2 + (-4) * u2 * x1) =
      (1 * U2 + 1 * u2) * ((-1) * U1 * h + 2 * X1 + (-1) * h * u1 + (-2) * x1) +
      ((-1) * U1 + (-1) * u1) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) +
      (1 * X1 + 1 * x1) * (2 * U2 + 1 * X0 * X0 * X2 * h + 1 * X0 * X0 * h * x2 + 1 * X1 * X1 * X2 * h + 1 * X1 * X1 * h * x2 + 1 * X2 * X2 * X2 * h + 1 * X2 * X2 * h * x2 + 2 * X2 * h + 1 * X2 * h * x0 * x0 + 1 * X2 * h * x1 * x1 + 1 * X2 * h * x2 * x2 + 1 * h * x0 * x0 * x2 + 1 * h * x1 * x1 * x2 + 2 * h * x2 + 1 * h * x2 * x2 * x2 + (-2) * u2) +
      ((-1) * X2 + (-1) * x2) * (2 * U1 + 1 * X0 * X0 * X1 * h + 1 * X0 * X0 * h * x1 + 1 * X1 * X1 * X1 * h + 1 * X1 * X1 * h * x1 + 1 * X1 * X2 * X2 * h + 2 * X1 * h + 1 * X1 * h * x0 * x0 + 1 * X1 * h * x1 * x1 + 1 * X1 * h * x2 * x2 + 1 * X2 * X2 * h * x1 + 1 * h * x0 * x0 * x1 + 2 * h * x1 + 1 * h * x1 * x1 * x1 + 1 * h * x1 * x2 * x2 + (-2) * u1) := by
  constructor
  · decide
  · grobner

theorem orbit_L1 (U0 U2 X0 X1 X2 h u0 u2 x0 x1 x2 : Int) :
    (0 : Int) < 2 ∧
    (4 * U0 * X2 + (-4) * U2 * X0 + (-4) * u0 * x2 + 4 * u2 * x0) =
      (1 * U0 + 1 * u0) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) +
      ((-1) * U2 + (-1) * u2) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      (1 * X2 + 1 * x2) * (2 * U0 + 1 * X0 * X0 * X0 * h + 1 * X0 * X0 * h * x0 + 1 * X0 * X1 * X1 * h + 1 * X0 * X2 * X2 * h + 2 * X0 * h + 1 * X0 * h * x0 * x0 + 1 * X0 * h * x1 * x1 + 1 * X0 * h * x2 * x2 + 1 * X1 * X1 * h * x0 + 1 * X2 * X2 * h * x0 + 2 * h * x0 + 1 * h * x0 * x0 * x0 + 1 * h * x0 * x1 * x1 + 1 * h * x0 * x2 * x2 + (-2) * u0) +
      ((-1) * X0 + (-1) * x0) * (2 * U2 + 1 * X0 * X0 * X2 * h + 1 * X0 * X0 * h * x2 + 1 * X1 * X1 * X2 * h + 1 * X1 * X1 * h * x2 + 1 * X2 * X2 * X2 * h + 1 * X2 * X2 * h * x2 + 2 * X2 * h + 1 * X2 * h * x0 * x0 + 1 * X2 * h * x1 * x1 + 1 * X2 * h * x2 * x2 + 1 * h * x0 * x0 * x2 + 1 * h * x1 * x1 * x2 + 2 * h * x2 + 1 * h * x2 * x2 * x2 + (-2) * u2) := by
  constructor
  · decide
  · grobner

theorem orbit_L2 (U0 U1 X0 X1 X2 h u0 u1 x0 x1 x2 : Int) :
    (0 : Int) < 2 ∧
    ((-4) * U0 * X1 + 4 * U1 * X0 + 4 * u0 * x1 + (-4) * u1 * x0) =
      (1 * U1 + 1 * u1) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      ((-1) * U0 + (-1) * u0) * ((-1) * U1 * h + 2 * X1 + (-1) * h * u1 + (-2) * x1) +
      (1 * X0 + 1 * x0) * (2 * U1 + 1 * X0 * X0 * X1 * h + 1 * X0 * X0 * h * x1 + 1 * X1 * X1 * X1 * h + 1 * X1 * X1 * h * x1 + 1 * X1 * X2 * X2 * h + 2 * X1 * h + 1 * X1 * h * x0 * x0 + 1 * X1 * h * x1 * x1 + 1 * X1 * h * x2 * x2 + 1 * X2 * X2 * h * x1 + 1 * h * x0 * x0 * x1 + 2 * h * x1 + 1 * h * x1 * x1 * x1 + 1 * h * x1 * x2 * x2 + (-2) * u1) +
      ((-1) * X1 + (-1) * x1) * (2 * U0 + 1 * X0 * X0 * X0 * h + 1 * X0 * X0 * h * x0 + 1 * X0 * X1 * X1 * h + 1 * X0 * X2 * X2 * h + 2 * X0 * h + 1 * X0 * h * x0 * x0 + 1 * X0 * h * x1 * x1 + 1 * X0 * h * x2 * x2 + 1 * X1 * X1 * h * x0 + 1 * X2 * X2 * h * x0 + 2 * h * x0 + 1 * h * x0 * x0 * x0 + 1 * h * x0 * x1 * x1 + 1 * h * x0 * x2 * x2 + (-2) * u0) := by
  constructor
  · decide
  · grobner

theorem joint_balance (U0 X0 h u0 x0 : Int) :
    (0 : Int) < 2 ∧
    (2 * U0 * U0 + 4 * U0 * U0 * h + 8 * U0 * h * u0 + 6 * X0 * X0 + 2 * X0 * X0 * X0 * X0 + 4 * h * u0 * u0 + (-2) * u0 * u0 + (-6) * x0 * x0 + (-2) * x0 * x0 * x0 * x0) =
      (3 * X0 + 1 * X0 * X0 * X0 + 1 * X0 * X0 * x0 + 1 * X0 * x0 * x0 + 3 * x0 + 1 * x0 * x0 * x0) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      (1 * U0 + 1 * u0) * (2 * U0 + 4 * U0 * h + 1 * X0 * X0 * X0 * h + 1 * X0 * X0 * h * x0 + 3 * X0 * h + 1 * X0 * h * x0 * x0 + 4 * h * u0 + 3 * h * x0 + 1 * h * x0 * x0 * x0 + (-2) * u0) := by
  constructor
  · decide
  · grobner

theorem alt_top_energy (X0 X1 X2 h x0 x1 x2 : Int) :
    (0 : Int) < 16 ∧
    (16 * X0 * X0 + 24 * X1 * X1 + 56 * X2 * X2 + (-16) * x0 * x0 + (-24) * x1 * x1 + (-56) * x2 * x2) =
      (1 * X0 + 1 * x0) * (16 * X0 + (-8) * X1 * X2 * h + (-8) * X1 * h * x2 + (-8) * X2 * h * x1 + (-8) * h * x1 * x2 + (-16) * x0) +
      (3 * X1 + 3 * x1) * (5 * X0 * X2 * h + 5 * X0 * h * x2 + 8 * X1 + 5 * X2 * h * x0 + 5 * h * x0 * x2 + (-8) * x1) +
      (7 * X2 + 7 * x2) * ((-1) * X0 * X1 * h + (-1) * X0 * h * x1 + (-1) * X1 * h * x0 + 8 * X2 + (-1) * h * x0 * x1 + (-8) * x2) := by
  constructor
  · decide
  · grobner

theorem alt_top_casimir (X0 X1 X2 h x0 x1 x2 : Int) :
    (0 : Int) < 8 ∧
    (8 * X0 * X0 + 8 * X1 * X1 + 8 * X2 * X2 + (-8) * x0 * x0 + (-8) * x1 * x1 + (-8) * x2 * x2) =
      (1 * X0 + 1 * x0) * (8 * X0 + (-4) * X1 * X2 * h + (-4) * X1 * h * x2 + (-4) * X2 * h * x1 + (-4) * h * x1 * x2 + (-8) * x0) +
      (1 * X1 + 1 * x1) * (5 * X0 * X2 * h + 5 * X0 * h * x2 + 8 * X1 + 5 * X2 * h * x0 + 5 * h * x0 * x2 + (-8) * x1) +
      (1 * X2 + 1 * x2) * ((-1) * X0 * X1 * h + (-1) * X0 * h * x1 + (-1) * X1 * h * x0 + 8 * X2 + (-1) * h * x0 * x1 + (-8) * x2) := by
  constructor
  · decide
  · grobner

theorem alt_orbit_energy (U0 U1 U2 X0 X1 X2 h u0 u1 u2 x0 x1 x2 : Int) :
    (0 : Int) < 8 ∧
    (8 * U0 * U0 + 8 * U1 * U1 + 8 * U2 * U2 + 12 * X0 * X0 + 14 * X0 * X0 * X0 * X0 + 28 * X0 * X0 * X1 * X1 + 28 * X0 * X0 * X2 * X2 + 12 * X1 * X1 + 14 * X1 * X1 * X1 * X1 + 28 * X1 * X1 * X2 * X2 + 12 * X2 * X2 + 14 * X2 * X2 * X2 * X2 + (-8) * u0 * u0 + (-8) * u1 * u1 + (-8) * u2 * u2 + (-12) * x0 * x0 + (-14) * x0 * x0 * x0 * x0 + (-28) * x0 * x0 * x1 * x1 + (-28) * x0 * x0 * x2 * x2 + (-12) * x1 * x1 + (-14) * x1 * x1 * x1 * x1 + (-28) * x1 * x1 * x2 * x2 + (-12) * x2 * x2 + (-14) * x2 * x2 * x2 * x2) =
      (6 * X0 + 7 * X0 * X0 * X0 + 7 * X0 * X0 * x0 + 7 * X0 * X1 * X1 + 7 * X0 * X2 * X2 + 7 * X0 * x0 * x0 + 7 * X0 * x1 * x1 + 7 * X0 * x2 * x2 + 7 * X1 * X1 * x0 + 7 * X2 * X2 * x0 + 6 * x0 + 7 * x0 * x0 * x0 + 7 * x0 * x1 * x1 + 7 * x0 * x2 * x2) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      (7 * X0 * X0 * X1 + 7 * X0 * X0 * x1 + 6 * X1 + 7 * X1 * X1 * X1 + 7 * X1 * X1 * x1 + 7 * X1 * X2 * X2 + 7 * X1 * x0 * x0 + 7 * X1 * x1 * x1 + 7 * X1 * x2 * x2 + 7 * X2 * X2 * x1 + 7 * x0 * x0 * x1 + 6 * x1 + 7 * x1 * x1 * x1 + 7 * x1 * x2 * x2) * ((-1) * U1 * h + 2 * X1 + (-1) * h * u1 + (-2) * x1) +
      (7 * X0 * X0 * X2 + 7 * X0 * X0 * x2 + 7 * X1 * X1 * X2 + 7 * X1 * X1 * x2 + 6 * X2 + 7 * X2 * X2 * X2 + 7 * X2 * X2 * x2 + 7 * X2 * x0 * x0 + 7 * X2 * x1 * x1 + 7 * X2 * x2 * x2 + 7 * x0 * x0 * x2 + 7 * x1 * x1 * x2 + 6 * x2 + 7 * x2 * x2 * x2) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) +
      (1 * U0 + 1 * u0) * (8 * U0 + 7 * X0 * X0 * X0 * h + 7 * X0 * X0 * h * x0 + 7 * X0 * X1 * X1 * h + 7 * X0 * X2 * X2 * h + 6 * X0 * h + 7 * X0 * h * x0 * x0 + 7 * X0 * h * x1 * x1 + 7 * X0 * h * x2 * x2 + 7 * X1 * X1 * h * x0 + 7 * X2 * X2 * h * x0 + 6 * h * x0 + 7 * h * x0 * x0 * x0 + 7 * h * x0 * x1 * x1 + 7 * h * x0 * x2 * x2 + (-8) * u0) +
      (1 * U1 + 1 * u1) * (8 * U1 + 7 * X0 * X0 * X1 * h + 7 * X0 * X0 * h * x1 + 7 * X1 * X1 * X1 * h + 7 * X1 * X1 * h * x1 + 7 * X1 * X2 * X2 * h + 6 * X1 * h + 7 * X1 * h * x0 * x0 + 7 * X1 * h * x1 * x1 + 7 * X1 * h * x2 * x2 + 7 * X2 * X2 * h * x1 + 7 * h * x0 * x0 * x1 + 6 * h * x1 + 7 * h * x1 * x1 * x1 + 7 * h * x1 * x2 * x2 + (-8) * u1) +
      (1 * U2 + 1 * u2) * (8 * U2 + 7 * X0 * X0 * X2 * h + 7 * X0 * X0 * h * x2 + 7 * X1 * X1 * X2 * h + 7 * X1 * X1 * h * x2 + 7 * X2 * X2 * X2 * h + 7 * X2 * X2 * h * x2 + 6 * X2 * h + 7 * X2 * h * x0 * x0 + 7 * X2 * h * x1 * x1 + 7 * X2 * h * x2 * x2 + 7 * h * x0 * x0 * x2 + 7 * h * x1 * x1 * x2 + 6 * h * x2 + 7 * h * x2 * x2 * x2 + (-8) * u2) := by
  constructor
  · decide
  · grobner

theorem alt_orbit_L0 (U1 U2 X0 X1 X2 h u1 u2 x0 x1 x2 : Int) :
    (0 : Int) < 8 ∧
    ((-16) * U1 * X2 + 16 * U2 * X1 + 16 * u1 * x2 + (-16) * u2 * x1) =
      (1 * U2 + 1 * u2) * ((-4) * U1 * h + 8 * X1 + (-4) * h * u1 + (-8) * x1) +
      ((-1) * U1 + (-1) * u1) * ((-4) * U2 * h + 8 * X2 + (-4) * h * u2 + (-8) * x2) +
      (1 * X1 + 1 * x1) * (8 * U2 + 7 * X0 * X0 * X2 * h + 7 * X0 * X0 * h * x2 + 7 * X1 * X1 * X2 * h + 7 * X1 * X1 * h * x2 + 7 * X2 * X2 * X2 * h + 7 * X2 * X2 * h * x2 + 6 * X2 * h + 7 * X2 * h * x0 * x0 + 7 * X2 * h * x1 * x1 + 7 * X2 * h * x2 * x2 + 7 * h * x0 * x0 * x2 + 7 * h * x1 * x1 * x2 + 6 * h * x2 + 7 * h * x2 * x2 * x2 + (-8) * u2) +
      ((-1) * X2 + (-1) * x2) * (8 * U1 + 7 * X0 * X0 * X1 * h + 7 * X0 * X0 * h * x1 + 7 * X1 * X1 * X1 * h + 7 * X1 * X1 * h * x1 + 7 * X1 * X2 * X2 * h + 6 * X1 * h + 7 * X1 * h * x0 * x0 + 7 * X1 * h * x1 * x1 + 7 * X1 * h * x2 * x2 + 7 * X2 * X2 * h * x1 + 7 * h * x0 * x0 * x1 + 6 * h * x1 + 7 * h * x1 * x1 * x1 + 7 * h * x1 * x2 * x2 + (-8) * u1) := by
  constructor
  · decide
  · grobner

theorem alt_orbit_L1 (U0 U2 X0 X1 X2 h u0 u2 x0 x1 x2 : Int) :
    (0 : Int) < 8 ∧
    (16 * U0 * X2 + (-16) * U2 * X0 + (-16) * u0 * x2 + 16 * u2 * x0) =
      (1 * U0 + 1 * u0) * ((-4) * U2 * h + 8 * X2 + (-4) * h * u2 + (-8) * x2) +
      ((-1) * U2 + (-1) * u2) * ((-4) * U0 * h + 8 * X0 + (-4) * h * u0 + (-8) * x0) +
      (1 * X2 + 1 * x2) * (8 * U0 + 7 * X0 * X0 * X0 * h + 7 * X0 * X0 * h * x0 + 7 * X0 * X1 * X1 * h + 7 * X0 * X2 * X2 * h + 6 * X0 * h + 7 * X0 * h * x0 * x0 + 7 * X0 * h * x1 * x1 + 7 * X0 * h * x2 * x2 + 7 * X1 * X1 * h * x0 + 7 * X2 * X2 * h * x0 + 6 * h * x0 + 7 * h * x0 * x0 * x0 + 7 * h * x0 * x1 * x1 + 7 * h * x0 * x2 * x2 + (-8) * u0) +
      ((-1) * X0 + (-1) * x0) * (8 * U2 + 7 * X0 * X0 * X2 * h + 7 * X0 * X0 * h * x2 + 7 * X1 * X1 * X2 * h + 7 * X1 * X1 * h * x2 + 7 * X2 * X2 * X2 * h + 7 * X2 * X2 * h * x2 + 6 * X2 * h + 7 * X2 * h * x0 * x0 + 7 * X2 * h * x1 * x1 + 7 * X2 * h * x2 * x2 + 7 * h * x0 * x0 * x2 + 7 * h * x1 * x1 * x2 + 6 * h * x2 + 7 * h * x2 * x2 * x2 + (-8) * u2) := by
  constructor
  · decide
  · grobner

theorem alt_orbit_L2 (U0 U1 X0 X1 X2 h u0 u1 x0 x1 x2 : Int) :
    (0 : Int) < 8 ∧
    ((-16) * U0 * X1 + 16 * U1 * X0 + 16 * u0 * x1 + (-16) * u1 * x0) =
      (1 * U1 + 1 * u1) * ((-4) * U0 * h + 8 * X0 + (-4) * h * u0 + (-8) * x0) +
      ((-1) * U0 + (-1) * u0) * ((-4) * U1 * h + 8 * X1 + (-4) * h * u1 + (-8) * x1) +
      (1 * X0 + 1 * x0) * (8 * U1 + 7 * X0 * X0 * X1 * h + 7 * X0 * X0 * h * x1 + 7 * X1 * X1 * X1 * h + 7 * X1 * X1 * h * x1 + 7 * X1 * X2 * X2 * h + 6 * X1 * h + 7 * X1 * h * x0 * x0 + 7 * X1 * h * x1 * x1 + 7 * X1 * h * x2 * x2 + 7 * X2 * X2 * h * x1 + 7 * h * x0 * x0 * x1 + 6 * h * x1 + 7 * h * x1 * x1 * x1 + 7 * h * x1 * x2 * x2 + (-8) * u1) +
      ((-1) * X1 + (-1) * x1) * (8 * U0 + 7 * X0 * X0 * X0 * h + 7 * X0 * X0 * h * x0 + 7 * X0 * X1 * X1 * h + 7 * X0 * X2 * X2 * h + 6 * X0 * h + 7 * X0 * h * x0 * x0 + 7 * X0 * h * x1 * x1 + 7 * X0 * h * x2 * x2 + 7 * X1 * X1 * h * x0 + 7 * X2 * X2 * h * x0 + 6 * h * x0 + 7 * h * x0 * x0 * x0 + 7 * h * x0 * x1 * x1 + 7 * h * x0 * x2 * x2 + (-8) * u0) := by
  constructor
  · decide
  · grobner

theorem alt_joint_balance (U0 X0 h u0 x0 : Int) :
    (0 : Int) < 4 ∧
    (4 * U0 * U0 + 6 * U0 * U0 * h + 12 * U0 * h * u0 + 8 * X0 * X0 + 6 * X0 * X0 * X0 * X0 + 6 * h * u0 * u0 + (-4) * u0 * u0 + (-8) * x0 * x0 + (-6) * x0 * x0 * x0 * x0) =
      (4 * X0 + 3 * X0 * X0 * X0 + 3 * X0 * X0 * x0 + 3 * X0 * x0 * x0 + 4 * x0 + 3 * x0 * x0 * x0) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      (1 * U0 + 1 * u0) * (4 * U0 + 6 * U0 * h + 3 * X0 * X0 * X0 * h + 3 * X0 * X0 * h * x0 + 4 * X0 * h + 3 * X0 * h * x0 * x0 + 6 * h * u0 + 4 * h * x0 + 3 * h * x0 * x0 * x0 + (-4) * u0) := by
  constructor
  · decide
  · grobner

theorem em_shell (U0 U1 U2 U3 h u0 u1 u2 u3 : Int) :
    (0 : Int) < 8 ∧
    ((-8) * U0 * U0 + 8 * U1 * U1 + 8 * U2 * U2 + 8 * U3 * U3 + 8 * u0 * u0 + (-8) * u1 * u1 + (-8) * u2 * u2 + (-8) * u3 * u3) =
      ((-1) * U0 + (-1) * u0) * (8 * U0 + 3 * U2 * h + 3 * h * u2 + (-8) * u0) +
      (1 * U1 + 1 * u1) * (8 * U1 + 5 * U2 * h + 5 * h * u2 + (-8) * u1) +
      (1 * U2 + 1 * u2) * (3 * U0 * h + (-5) * U1 * h + 8 * U2 + 3 * h * u0 + (-5) * h * u1 + (-8) * u2) +
      (1 * U3 + 1 * u3) * (8 * U3 + (-8) * u3) := by
  constructor
  · decide
  · grobner

theorem em_K0 (U0 U2 X2 h u0 u2 x2 : Int) :
    (0 : Int) < 8 ∧
    (8 * U0 + 6 * X2 + (-8) * u0 + (-6) * x2) =
      (1) * (8 * U0 + 3 * U2 * h + 3 * h * u2 + (-8) * u0) +
      (3) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) := by
  constructor
  · decide
  · grobner

theorem em_K1 (U1 U2 X2 h u1 u2 x2 : Int) :
    (0 : Int) < 8 ∧
    (8 * U1 + 10 * X2 + (-8) * u1 + (-10) * x2) =
      (1) * (8 * U1 + 5 * U2 * h + 5 * h * u2 + (-8) * u1) +
      (5) * ((-1) * U2 * h + 2 * X2 + (-1) * h * u2 + (-2) * x2) := by
  constructor
  · decide
  · grobner

theorem em_K2 (U0 U1 U2 X0 X1 h u0 u1 u2 x0 x1 : Int) :
    (0 : Int) < 8 ∧
    (8 * U2 + 6 * X0 + (-10) * X1 + (-8) * u2 + (-6) * x0 + 10 * x1) =
      (1) * (3 * U0 * h + (-5) * U1 * h + 8 * U2 + 3 * h * u0 + (-5) * h * u1 + (-8) * u2) +
      (3) * ((-1) * U0 * h + 2 * X0 + (-1) * h * u0 + (-2) * x0) +
      ((-5)) * ((-1) * U1 * h + 2 * X1 + (-1) * h * u1 + (-2) * x1) := by
  constructor
  · decide
  · grobner

theorem em_K3 (U3 u3 : Int) :
    (0 : Int) < 1 ∧
    (1 * U3 + (-1) * u3) =
      (1) * (1 * U3 + (-1) * u3) := by
  constructor
  · decide
  · grobner

end VergePhys

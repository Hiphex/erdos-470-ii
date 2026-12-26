module

public import Weird470.SlabGrid
public import Weird470.PositiveShifts

/-!
# Numerical parameters for the finite bilinear estimate

These quantities depend only on the scales, sup and difference bounds,
and the size assumed for the normalized central quadratic sums.
-/

@[expose] public section

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def logScale (X : ℕ) := 1 + Real.log (2*(X:ℝ)+2)

def variation (F L : ℝ) := 4 * F^3 * L

def slabLoss (X H M A B : ℕ) (F L : ℝ) : ℝ :=
  (A:ℝ)*B * ((2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M)) +
  B * (2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X) * logScale X

def drift (X M A B ℓ : ℕ) : ℝ :=
  ((ℓ:ℝ)+A) * (2+B+(ℓ:ℝ)*X/(M:ℝ)^2) + B*((ℓ:ℝ)+A)

def cellLoss (X H M A B ℓ K : ℕ) (F L : ℝ) : ℝ :=
  let D := drift X M A B ℓ
  let Z := variation F L
  let T := 2*(H:ℝ)+1
  (A:ℝ)*B *
    (ℓ * (((B:ℝ)+1)*F^4 + T*F^4/M) +
     M * (2*((B:ℝ)+1)*Z*D + T*(Z*D/M + F^4*ℓ/(M:ℝ)^2)) +
     M * (4*(M:ℝ)*((B:ℝ)+1)*Z * logScale X * ((1:ℝ)/K + 10000*logScale X/ℓ)))

variable {N : ℕ} [NeZero N]

structure BlockReady (p : Parameters) (V : Finset (ZMod N))
    (X H M A B ℓ K : ℕ) (F L E : ℝ) : Prop where
  pad : 4*H + 2*M*B + 1 < N
  rows : V ⊆ gridRows N H
  cuts : Admissible p X A B V F L E
  shiftA : 4*M*H/(X-H) ≤ A
  shiftB : 2*H/M ≤ B
  shortA : A ≤ X
  cell : 1 ≤ ℓ
  modes : 1 ≤ K
  cellWidth : 2*ℓ ≤ M
  bandWidth : 2*K ≤ M
  slopeRound : K*ℓ ≤ M
  slopeStep : K*X*ℓ^2 ≤ M^3

def blockCost (p : Parameters) (V : Finset (ZMod N))
    (X H M A B ℓ K : ℕ) (F L E : ℝ) : ℝ :=
  10*(X:ℝ)*H *
    (4*(cellLoss X H M A B ℓ K F L + slabLoss X H M A B F L +
      N * hyperLoss p (gridRows N H) V A B (2*M/(X:ℝ)) F L E) + shiftError M A B F)

end PrimeReduction.Lattice
end

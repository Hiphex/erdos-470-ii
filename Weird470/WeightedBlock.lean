module

public import Weird470.ResidueBlock
public import Weird470.WeightedRows
public import Weird470.WeightedDyadic

/-!
# Finite weighted Type II estimate for a single block

All errors are explicit. The hypotheses below are scalar size
conditions, positivity and average bounds on the divisor weight,
and finitely many rational quadratic-wave tests.
-/

@[expose] public section

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {N : ℕ} [NeZero N] {X H M A B R ℓ K T : ℕ}
    {g c a b : ℕ → ℝ} {C L D d δ ρ E : ℝ} {p : Parameters}

structure WeightedReady (p : Parameters) (N X H M A B R ℓ K T : ℕ)
    [NeZero N] (C L D d δ ρ E : ℝ) : Prop where
  cells : ResReady X H M B R ℓ K
  largeM : R ≤ M
  shortM : R*M ≤ H
  fit : M ≤ H
  positive : 0 < H
  sep : 2*H ≤ X
  shift : 4*M*H/(X-H) ≤ A
  width : A ≤ X
  sideA : R^4 ≤ A
  sideB : R^4 ≤ B
  pad : 4*H + 2*M*B + 1 < N
  dpos : 0 < d
  mode : 1 ≤ D
  scale : p.T = D^2
  wide : ((H:ℝ)/d^2)⁻¹ * (((C+1)*A)*((C+1)*B)) ≤ ρ
  small : Real.sqrt (2*M/(X:ℝ)*((C+1)*A)) * ((C+1)*B) *
      (2 * Real.sqrt ((H:ℝ)/d^2)) ≤ δ
  fourier : Admissible p X A B (wideRows N H (d^2)) C L E
  denom : p.denom ≤ T
  num : p.num ≤ T
  freq : p.chirpFreq/N ≤ T*(H:ℝ)/X
  error : (H:ℝ)/T ≤ N * E

def weightedCost (p : Parameters) (N X H M A B R ℓ K : ℕ)
    [NeZero N] (C L D d δ ρ E : ℝ) :=
  4 * (A*(B:ℝ)*(R:ℝ)^4 * resCellLoss X H M A B R ℓ K C L +
    (R:ℝ)^4 * slabLoss X H M A B C L +
    N * wHyperLoss p (wideRows N H (d^2)) A B D (C+1) δ ρ C L E) +
    shiftError M A B (R*C)

theorem wMoment_bound (hC : 1 ≤ C) (hc : Majorant R c C) (h : Window X H g C L)
    (hw : RationalWaves X H T g)
    (r : WeightedReady p N X H M A B R ℓ K T C L D d δ ρ E) :
    wMoment X H M g (divisorSum R c) ≤ weightedCost p N X H M A B R ℓ K C L D d δ ρ E := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast r.positive
  have hp : 1 ≤ C+1 := by linarith
  have hp' : 0 < C+1 := by linarith
  have hρ : 0 ≤ ρ := le_trans (by positivity) r.wide
  have ha : ShiftWeight A (C+1) (shiftDensity R c) := hc.shift_square r.sideA
  have hb : ShiftWeight B (C+1) (shiftDensity R c) := hc.shift_square r.sideB
  have hm := r.cells.positive
  have he := wMoment_le_shifts hm h.sep r.shift r.cells.shift
    (mul_nonneg (Nat.cast_nonneg R) h.nonneg) (wProduct_bound hc h)
  have h₁ := shift_to_mean hc (resCellLoss_nonneg h M A B R ℓ K) (row_approx h r.sep r.cells A)
  have h₂ := wMean_sub_slab h hm r.cells.square r.width B hc.shift_upper hc.shift_upper
  rw [← pow_mul,show 2*2=4 by decide] at h₂
  have h₃ := wSlab_bound h r.pad wideRows_sub r.fourier hρ
    (fun _ hu => (wide_size hh r.dpos hp ha hb hu X M).trans r.wide)
    ((discard_size h.Xpos r.dpos hp ha hb M H).trans r.small) hp ha hb r.mode r.scale
    (hw.central h (by have := r.pad; omega) r.denom r.num r.freq r.error)
  unfold weightedCost
  apply he.trans
  refine add_le_add ?_ (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith only [(le_abs_self _).trans h₁,(le_abs_self _).trans h₂,(le_abs_self _).trans h₃]

theorem weighted_block (hC : 1 ≤ C) (hc : Majorant R c C) (h : Window X H g C L)
    (hw : RationalWaves X H T g)
    (r : WeightedReady p N X H M A B R ℓ K T C L D d δ ρ E)
    (ha : ∀ m, |a m| ≤ divisorSum R c m) (hb : ∀ n, |b n| ≤ divisorSum R c n) :
    |∑ m ∈ Ico M (2*M), ∑ n ∈ Icc 1 (X+H), a m * b n * productWeight X H g m n| ^ 4 ≤
      72 * C^4 * X * H * weightedCost p N X H M A B R ℓ K C L D d δ ρ E := by
  exact (wBlock_fourth r.cells.positive r.largeM r.shortM r.fit h.sep.le hC hc ha hb).trans
    (mul_le_mul_of_nonneg_left (wMoment_bound hC hc h hw r) (by positivity))


end Erdos470.Elementary
end

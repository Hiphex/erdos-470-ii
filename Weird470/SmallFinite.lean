module

public import Weird470.SmallBad

/-!
# Finite transfer from rough bilinear cancellation

At most two bilinear sums and one narrow-factor error are needed per
position. Both the geometric width and the requested bilinear accuracy
are e, so the final bound is linear in e.
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma unscale (z N k H : ℕ) (g : ℕ → ℝ) :
    ‖multilinear z N k (rescale H g)‖ =
      |∑ v ∈ tapes z N (Fin k), g (∏ j, v j)| / H := by
  simp only [multilinear,rescale,← sum_div,← Complex.ofReal_sum,norm_div,Complex.norm_real,
    Real.norm_eq_abs,Complex.norm_natCast]

lemma Bounds.real_sum (b : Bounds X H K U A N δ e)
    (hwin : Window X (3*H) g 192 L)
    (hb : WeightedBilinear X (3*H) U g (rho ⌊(X:ℝ)^δ⌋₊) E)
    (hk : k < K) :
    |∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ N (Fin (k+1)), g (∏ j, v j)| ≤
      ((k:ℝ)+1) * (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) := by
  let z := ⌊(X:ℝ)^δ⌋₊
  have hzero : ∀ n ≤ U, g n = 0 := by
    intro n hn
    by_contra hg
    have hn' := (mem_Icc.mp (hwin.support _ hg)).1
    exact b.long.not_ge (hn'.trans (hn.trans (Nat.le_mul_of_pos_right _ (b.uf.trans b.un))))
  rw [split_large_real b.un,split_cross z k hzero,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have he : ((k:ℝ)+1) * (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) =
      ∑ _ : Fin (k+1), (2*(multiplicity K:ℝ)^2*E + bandCost X H K δ e) := by simp [mul_add]
  rw [he]
  refine sum_le_sum ?_
  intro i _
  refine (abs_add_le _ _).trans ?_
  have hl := large_le i hk hwin hb b.upper b.long
  have hc := cross_le i hk hwin hb b.upper
  have hn := b.narrow_le i hk hwin
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add hc hn)) hl).trans_eq (by ring)

def multiplier (K : ℕ) (δ : ℝ) :=
  (K:ℝ) * (6*(multiplicity K:ℝ)^2 + (multiplicity K:ℝ)*6144*36/δ^2)

lemma multiplier_pos (hK : 1 ≤ K) (δ : ℝ) : 0 < multiplier K δ := by
  have hp := mult_pos K
  unfold multiplier
  positivity

theorem Bounds.finite (b : Bounds X H K U A N δ e) (he : 0 < e)
    (hwin : Window X (3*H) g 192 L)
    (hb : WeightedBilinear X (3*H) U g (rho ⌊(X:ℝ)^δ⌋₊)
      (e*((3*H:ℕ):ℝ)/log (X:ℝ))) (hk : k < K) :
    log (X:ℝ) * ‖multilinear ⌊(X:ℝ)^δ⌋₊ N (k+1) (rescale H g)‖ ≤ multiplier K δ * e := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast b.x
  have hw := log_pos hx
  have hh := b.h
  have hd := b.delta
  rw [unscale]
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (b.real_sum hwin hb hk) (by positivity)) hw.le)
  have hc : (k:ℝ)+1 ≤ K := by exact_mod_cast hk
  unfold multiplier bandCost
  push_cast
  calc
    _ = ((k:ℝ)+1) * (6*(multiplicity K:ℝ)^2 + (multiplicity K:ℝ)*6144*36/δ^2) * e := by
      field_simp
      ring
    _ ≤ _ := by gcongr


end Small
end Erdos470.Elementary.Transfer
end

module

public import Weird470.SmallGrowth
public import Weird470.WeightedEstimate

/-!
# Small-factor multilinear cancellation

Use the positive sieve majorant at level X^(e/2000) to get the
rough bilinear bound with accuracy e. The first-crossing decomposition
then gives a normalized error at most multiplier K δ times e. Both
the width e and the list of required rational waves are fixed before X.
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open PrimeReduction.Lattice Erdos470.Elementary.Transfer.Small

theorem small_bilinear : SmallBilinear := by
  intro δ ε K hδ hδ' hnum hε
  have hK : 1 ≤ K := by
    by_contra! h
    simp [show K = 0 by omega] at hnum
  let e := min 0.001 (ε / multiplier K δ)
  have hm := multiplier_pos hK δ
  have he : 0 < e := by unfold e; positivity
  have he' : e ≤ 0.001 := min_le_left _ _
  have hc : multiplier K δ * e ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hm).mp (min_le_right _ _)
  obtain ⟨C,hC,hmajor⟩ := hasMajorant hδ (by positivity : 0 < e/2000)
  let D := max C (10^8)
  have hcd : C ≤ D := le_max_left _ _
  have hd : 10^8 ≤ D := le_max_right _ _
  have hd' : 192 ≤ D := le_trans (by norm_num) hd
  obtain ⟨T,hT,hr⟩ := rough_estimate (hC.trans hcd) he
  refine ⟨e,T,he,he',hT,?_⟩
  filter_upwards [hmajor,ev_range he T,ev_bounds he he' hδ hδ' hK hnum]
    with X hmaj hrange hbounds
  intro H g L hH hwin hL hw k hk
  obtain ⟨c,hc',hdom⟩ := hmaj
  have hmaj' : Majorant ⌊(X:ℝ)^(e/2000)⌋₊ c D :=
    ⟨hc'.nonneg,hc'.mass,hc'.mean.trans hcd,hc'.fourth.trans hcd⟩
  have hwin' : Window X (3*H) g D L :=
    ⟨hwin.sep,hwin.nonneg.trans hd',hwin.diff_nonneg,hwin.support,
      fun n => (hwin.size n).trans hd',hwin.step⟩
  have hL' : L ≤ D*((3*H:ℕ):ℝ)/X := by
    apply hL.trans
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hd (Nat.cast_le.mpr (by omega)) (by positivity)
      (zero_le_one.trans (hC.trans hcd))
  have hR := hrange H hH
  have hb := hr hR hmaj' hdom hwin' hL' hw
  exact ((hbounds H hH hR.sep).finite he hwin hb hk).trans hc


end Erdos470.Elementary.Transfer
end

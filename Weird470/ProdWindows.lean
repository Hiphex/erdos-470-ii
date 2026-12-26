module

public import Weird470.ProdResidue
public import Weird470.HKernel

/-!
# Stability under finite linear combinations

The finite sharp-window estimates are closed under the box and residue sums.
-/

@[expose] public section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer

abbrev Windows := ℕ → ℝ → ℝ → ℝ → ℝ → ℂ

def GoodWindows (F : Windows) : Prop :=
  (∀ C ε : ℝ, 0 < C → 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ Y d e θ : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C → A * Y ≤ |θ| → |θ| ≤ (X:ℝ)^2 / 2 →
      ‖F X Y d e θ‖ ≤ ε) ∧
  (∀ C B ε : ℝ, 0 < C → 0 < B → 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ Y d e : ℝ, (X:ℝ)^((1:ℝ)/3) ≤ Y → Y ≤ (X:ℝ)^(0.335:ℝ) →
      -C ≤ d → d ≤ e → e ≤ C →
      ‖F X Y d e 0 - (((e-d)/B:ℝ):ℂ) * F X 1 0 B 0‖ ≤ ε)

variable {ι : Type} [Fintype ι] {F : ι → Windows} {G : Windows}
  {w : ι → ℂ} {ε : ℝ}

private theorem norm_sum_scaled (he : 0 < ε) (hw : ∀ i, ‖w i‖ ≤ 1)
    (z : ι → ℂ) (h : ∀ i, ‖z i‖ ≤ ε/((Fintype.card ι:ℝ)+1)) :
    ‖∑ i, w i * z i‖ ≤ ε := by
  have h₁ : 0 < (Fintype.card ι:ℝ)+1 := by positivity
  apply (norm_sum_le_of_le _ (n := fun _ => ε/((Fintype.card ι:ℝ)+1)) ?_).trans
  · rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ h₁]
    linarith
  · intro i _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (h i)

theorem GoodWindows.sum (hF : ∀ i, GoodWindows (F i)) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hG : ∀ᶠ X : ℕ in atTop, ∀ Y d e θ, G X Y d e θ = ∑ i, w i * F i X Y d e θ) :
    GoodWindows G := by
  constructor
  · intro C ε hC he
    have he' : 0 < ε/((Fintype.card ι:ℝ)+1) := by positivity
    choose A hA h using fun i => (hF i).1 C _ hC he'
    have hsum := sum_nonneg (s:=univ) (fun i _ => (hA i).le)
    refine ⟨(∑ i, A i)+1, by linarith, ?_⟩
    filter_upwards [eventually_all.mpr h, hG] with X h' hg
    intro Y d e θ hY hY' hd hde he'' hθ hθ'
    rw [hg]
    apply norm_sum_scaled he hw
    intro i
    have hy : 0 ≤ Y := (by positivity : 0 ≤ (X:ℝ)^((1:ℝ)/3)).trans hY
    have h₁ : A i ≤ (∑ i, A i)+1 :=
      (single_le_sum (f:=A) (fun i _ => (hA i).le) (mem_univ i)).trans
        (le_add_of_nonneg_right zero_le_one)
    exact h' i Y d e θ hY hY' hd hde he''
      ((mul_le_mul_of_nonneg_right h₁ hy).trans hθ) hθ'
  · intro C B ε hC hB he
    have he' : 0 < ε/((Fintype.card ι:ℝ)+1) := by positivity
    filter_upwards [eventually_all.mpr (fun i => (hF i).2 C B _ hC hB he'),hG]
      with X h' hg
    intro Y d e hY hY' hd hde he''
    rw [hg,hg,Finset.mul_sum,← sum_sub_distrib]
    simp_rw [mul_left_comm (((e-d)/B:ℝ):ℂ), ← mul_sub]
    exact norm_sum_scaled he hw _ (fun i => h' i Y d e hY hY' hd hde he'')

theorem GoodWindows.unweighted (hF : ∀ i, GoodWindows (F i))
    (hG : ∀ᶠ X : ℕ in atTop, ∀ Y d e θ, G X Y d e θ = ∑ i, F i X Y d e θ) :
    GoodWindows G := by
  apply GoodWindows.sum hF (w:=fun _ => 1) (fun _ => norm_one.le)
  simpa only [one_mul] using hG

variable {X k q : ℕ} {δ : ℝ} {a b : Fin k → ℝ} {ξ : Fin k → ℕ → ℂ}

def boxWindows (δ : ℝ) (a b : Fin k → ℝ) (ξ : Fin k → ℕ → ℂ) : Windows :=
  fun X Y d e θ => boxSum X δ a b ξ θ (sharpTest Y d e)

private theorem boxWindows_zero (hk : 0 < k) (hb : (∑ i, b i) ≤ 0.999)
    (hX : 1 ≤ X) {C Y d : ℝ} (hw : 1000*C ≤ log (X:ℝ)) (hC : 0 ≤ C)
    (hY : 1 ≤ Y) (hd : -C ≤ d) (e θ : ℝ) :
    boxWindows δ a b ξ X Y d e θ = 0 := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hl : 0 ≤ log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hdy : -C ≤ d/Y := (le_div_iff₀ (by linarith : 0 < Y)).mpr (by nlinarith)
  rw [boxWindows, boxSum_band_eq hk hX]
  apply sum_eq_zero
  intro n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast prod_band_pos hn
  have h : log ((n:ℝ)/X) ≤ d/Y := by
    rw [Real.log_div hn'.ne' hx.ne']
    linarith [prod_band_log_le hX hn, mul_le_mul_of_nonneg_right hb hl]
  simp [sharpTest, not_lt.mpr h]

private theorem goodWindows_zero (hk : 0 < k) (hb : (∑ i, b i) ≤ 0.999) :
    GoodWindows (boxWindows δ a b ξ) := by
  constructor
  · intro C ε hC he
    refine ⟨1,one_pos,?_⟩
    filter_upwards [eventually_ge_atTop 1,
      prod_nat_log_atTop.eventually (eventually_ge_atTop (1000*C))] with X hX hw
    intro Y d e θ hY _ hd _ _ _ _
    have hy : 1 ≤ Y :=
      (Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)).trans hY
    rw [boxWindows_zero hk hb hX hw hC.le hy hd, norm_zero]
    exact he.le
  · intro C B ε hC hB he
    filter_upwards [eventually_ge_atTop 1,
      prod_nat_log_atTop.eventually (eventually_ge_atTop (1000*C))] with X hX hw
    intro Y d e hY _ hd _ _
    have hy : 1 ≤ Y :=
      (Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)).trans hY
    rw [boxWindows_zero hk hb hX hw hC.le hy hd,
      boxWindows_zero hk hb hX hw hC.le le_rfl (neg_nonpos.mpr hC.le),
      mul_zero, sub_zero, norm_zero]
    exact he.le

/-- The one-factor analytic input on each fixed residue class. -/
def AllProdLarge : Prop :=
  ∀ {q : ℕ} {δ a b : ℝ} {ξ : ℕ → ℂ}, 0 < q → 0 < δ → δ ≤ a → a < b → b ≤ 0.4 →
    Twist q ξ → HasProdLarge δ a b ξ

theorem goodWindows_residue (hLarge : AllProdLarge)
    (hk : 0 < k) (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ) (hδ' : δ ≤ 0.001)
    (hq : 0 < q) (r : BoxIndex k) (z : ResidueIndex k q) :
    GoodWindows (boxWindows δ (lowerBox δ r) (upperBox δ r) (factorResidue z)) := by
  by_cases hA : 0.998 ≤ ∑ i, lowerBox δ r i
  · exact hasSharpBox (largeBox_three hk hδ' r hA) hK hδ
      (lowerBox_le hk hδ' r) (lowerBox_lt_upper hk hδ' r) (upperBox_le hk hδ' r) hA
      (fun i => (factorResidue_twist z i).bound)
      (fun _ _ hb _ hc => hasProdKernel hb hc)
      (fun i => hLarge hq hδ (lowerBox_le hk hδ' r i) (lowerBox_lt_upper hk hδ' r i)
        (upperBox_le hk hδ' r i) (factorResidue_twist z i))
  · exact goodWindows_zero hk (upperBox_sum hk hδ r (not_le.mp hA))

theorem goodWindows_ideal (hLarge : AllProdLarge) (hk : 0 < k)
    (hK : (k:ℝ)*δ ≤ 2) (hδ : 0 < δ) (hδ' : δ ≤ 0.001) (hq : 0 < q)
    {f : ℕ → ℂ} (hf : Twist q f) :
    GoodWindows (fun X Y d e θ => smallTuple X δ k (idealTest X Y d e θ f)) := by
  let F (r : BoxIndex k) (z : ResidueIndex k q) :=
    boxWindows δ (lowerBox δ r) (upperBox δ r) (factorResidue z)
  let G (r : BoxIndex k) : Windows := fun X Y d e θ =>
    ∑ z : ResidueIndex k q, f (∏ i, (z i).val) * F r z X Y d e θ
  have hG (r : BoxIndex k) : GoodWindows (G r) :=
    GoodWindows.sum (F:=F r) (goodWindows_residue hLarge hk hK hδ hδ' hq r)
      (w:=fun z => f (∏ i, (z i).val)) (fun z => hf.bound _) (Eventually.of_forall
        fun _ _ _ _ _ => rfl)
  apply GoodWindows.unweighted hG
  filter_upwards [eventually_ge_atTop 1] with X hX
  exact smallTuple_ideal_eq hk hδ hδ' (by exact_mod_cast hX) hq hf

end Erdos470.Elementary.Transfer
end

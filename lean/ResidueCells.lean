import ResidueRows
import ResidueSpacing

/-!
# Complete cells of length uℓ

Exactly ℓ rows of such a cell belong to a prescribed class modulo u.
For the frozen rows in that class the progression step is u floor(X/m),
with period mv.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {X H M A B R ℓ K m n t a b u v i j : ℕ} {g : ℕ → ℝ} {F L : ℝ}

theorem offset_inside (hu : 1 ≤ u) (ht : t < ℓ) (m i : ℕ) :
    residueOffset u m i + u*t < u*ℓ := by
  have hh := Nat.mul_le_mul_left u (show t+1 ≤ ℓ from ht)
  rw [Nat.mul_add,Nat.mul_one] at hh
  have := residueOffset_lt hu m i
  omega

theorem sum_offset (hu : 1 ≤ u) (m i ℓ : ℕ) (f : ℕ → ℝ) :
    (∑ z ∈ range (u*ℓ), if m+z ≡ i [MOD u] then f z else 0) =
      ∑ t ∈ range ℓ, f (residueOffset u m i + u*t) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun t _ => residueOffset u m i + u*t)
  · intro t ht
    refine mem_filter.mpr ⟨mem_range.mpr (offset_inside hu (mem_range.mp ht) _ _),?_⟩
    rw [← Nat.add_assoc]
    exact Nat.ModEq.trans (show m + residueOffset u m i + u*t ≡ m + residueOffset u m i [MOD u]
      from Nat.add_mul_mod_self_left _ _ _) (residueOffset_spec hu m i)
  · intro t _ t' _ he
    exact Nat.eq_of_mul_eq_mul_left hu (Nat.add_left_cancel he)
  · intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hd : z ≡ residueOffset u m i [MOD u] :=
      Nat.ModEq.add_left_cancel' m (he.trans (residueOffset_spec hu m i).symm)
    have heq : z % u = residueOffset u m i :=
      hd.trans (Nat.mod_eq_of_lt (residueOffset_lt hu m i))
    have hl : z/u < ℓ := (Nat.div_lt_iff_lt_mul hu).mpr
      (by rw [Nat.mul_comm]; exact mem_range.mp hz')
    exact ⟨z/u,mem_range.mpr hl,by rw [← heq]; exact Nat.mod_add_div z u⟩
  · intros; rfl

private lemma res_frozen_mean (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hv' : v ≤ R^2) (hMX : M*R^2 ≤ X)
    (hB : 2*H/M ≤ B) (hw : 2*(u*ℓ) ≤ M) (hK : 1 ≤ K) (hb : 2*K ≤ M)
    (a b i j : ℕ) :
    |∑ t ∈ range ℓ, (restrictedFrozen X H g a b v j m (residueOffset u m i + u*t) -
      (v:ℝ)⁻¹ * cellMean X H g a b m)| ≤
      4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L * resProgressionLoss X ℓ K u v m := by
  have hm₀ := hm.trans (Nat.le_mul_of_pos_right m hv)
  have hm₁ : m*v ≤ 2*M*R^2 := Nat.mul_le_mul hm' hv'
  have hm₂ : m*v ≤ 2*X := by
    rw [Nat.mul_assoc] at hm₁
    omega
  have : NeZero (m*v) := ⟨by omega⟩
  have he := progression_mean hK (hb.trans hm₀) (by omega : m*v ≤ 2*X+2)
    (resPeriodic_diff h hM hm hv hB a b (residueOffset u m i) j) ℓ (u*(X/m))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  let P := resPeriodic X H g a b m v (residueOffset u m i) j
  have hr (t : ℕ) (ht : t ∈ range ℓ) :
      (↑(restrictedFrozen X H g a b v j m (residueOffset u m i + u*t) -
        (v:ℝ)⁻¹ * cellMean X H g a b m):ℂ) =
        P ((t:ZMod (m*v))*((u*(X/m):ℕ):ZMod (m*v))) - hat P 0 := by
    rw [Complex.ofReal_sub, resPeriodic_row h hX hM hm hw (offset_inside hu
      (mem_range.mp ht) m i)]
    unfold P
    rw [resPeriodic_mean]
  rw [sum_congr rfl hr]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (resProgressionLoss_nonneg _ _ _ _ _ _)
  have := h.var_nonneg
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm₁ : (↑(m*v):ℝ) ≤ 2*M*R^2)
    (by positivity : 0 ≤ 2*((B:ℝ)+1)*variation F L)).trans_eq (by ring)

def resDifference (X H : ℕ) (g : ℕ → ℝ) (a b u v i j m : ℕ) :=
  (if m ≡ i [MOD u] then restrictedRow X H g a b v j m else 0) -
  ((u:ℝ)*v)⁻¹ * meanRow X H g a b m

theorem resDifference_sum (X H M : ℕ) (g : ℕ → ℝ) (a b u v i j : ℕ) :
    (∑ m ∈ Ico M (2*M), resDifference X H g a b u v i j m) =
    resSum (Ico M (2*M)) u i (restrictedRow X H g a b v j) -
    ((u:ℝ)*v)⁻¹ * (∑ m ∈ Ico M (2*M), meanRow X H g a b m) := by
  simp only [resDifference,resSum,sum_sub_distrib,← mul_sum,sum_filter]

def partialCost (H M B : ℕ) (F : ℝ) :=
  ((B:ℝ)+1)*F^4 + (2*(H:ℝ)+1)*F^4/M

private lemma inv_one (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ((u:ℝ)*v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.mul_pos hu hv)

theorem res_partial (h : Window X H g F L)
    (hM : 1 ≤ M) (hm : M ≤ m) (hu : 1 ≤ u) (hv : 1 ≤ v) (hB : 2*H/M ≤ B)
    (a b i j : ℕ) : |resDifference X H g a b u v i j m| ≤ partialCost H M B F := by
  rw [resDifference,partialCost]
  apply (abs_sub _ _).trans
  apply add_le_add
  · split
    · rw [restrictedRow,resSum]
      exact subset_row_le h hM hB hm a b
    · rw [abs_zero]; positivity
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((u:ℝ)*v)⁻¹)]
    apply (mul_le_of_le_one_left (abs_nonneg _) (inv_one hu hv)).trans
    rw [meanRow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹),div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ (by exact_mod_cast hM) (Nat.cast_le.mpr hm))
      (h.corr_bound _ _) (abs_nonneg _) (by positivity)

#print axioms sum_offset

def resRowCost (X H M A B w : ℕ) (F L : ℝ) :=
  2*((B:ℝ)+1)*variation F L*drift X M A B w +
  (2*(H:ℝ)+1)*(variation F L*drift X M A B w/M + F^4*w/(M:ℝ)^2)

private lemma cell_split (hu : 1 ≤ u) (f z y : ℕ → ℝ) (m i v ℓ : ℕ) (Y : ℝ) :
    (∑ r ∈ range (u*ℓ), ((if m+r ≡ i [MOD u] then f r else 0) -
      ((u:ℝ)*v)⁻¹ * y r)) =
    ((∑ t ∈ range ℓ, (f (residueOffset u m i + u*t) - z (residueOffset u m i + u*t))) +
      ∑ r ∈ range (u*ℓ), ((u:ℝ)*v)⁻¹ * (Y - y r)) +
    ∑ t ∈ range ℓ, (z (residueOffset u m i + u*t) - (v:ℝ)⁻¹*Y) := by
  have hup : 0 < (u:ℝ) := by exact_mod_cast hu
  rw [sum_sub_distrib,sum_offset hu]
  simp only [sum_sub_distrib,mul_sub,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul]
  field_simp
  ring

theorem res_full (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hm' : m ≤ 2*M)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : u ≤ R^2) (hv' : v ≤ R^2) (hMX : M*R^2 ≤ X)
    (hB : 2*H/M ≤ B) (hw : 2*(R^2*ℓ) ≤ M) (hK : 1 ≤ K) (hk : 2*K ≤ M)
    (ha : a ≤ A) (hb : b ≤ B) (i j : ℕ) :
    |∑ r ∈ range (u*ℓ), resDifference X H g a b u v i j (m+r)| ≤
      (↑(u*ℓ):ℝ) * resRowCost X H M A B (R^2*ℓ) F L +
      4*(M:ℝ)*R^2*((B:ℝ)+1)*variation F L * resProgressionLoss X ℓ K u v m := by
  have hh := Nat.mul_le_mul_right ℓ hu'
  have hw' := (Nat.mul_le_mul_left 2 hh).trans hw
  have herr (t : ℕ) (ht : t ∈ range ℓ) :
      |restrictedRow X H g a b v j (m+(residueOffset u m i+u*t)) -
        restrictedFrozen X H g a b v j m (residueOffset u m i+u*t)| ≤
      2*((B:ℝ)+1)*variation F L * drift X M A B (R^2*ℓ) :=
    restricted_freeze h hM hm hB ((offset_inside hu (mem_range.mp ht) m i).trans_le hh) ha hb
  have hthaw (r : ℕ) (hr : r ∈ range (u*ℓ)) :
      |((u:ℝ)*v)⁻¹ * (cellMean X H g a b m - meanRow X H g a b (m+r))| ≤
      (2*(H:ℝ)+1) * (variation F L * drift X M A B (R^2*ℓ) / M +
        F^4 * (↑(R^2*ℓ):ℝ) / (M:ℝ)^2) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((u:ℝ)*v)⁻¹)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_one hu hv)).trans
      (h.thaw_error hM hm ((mem_range.mp hr).trans_le hh) ha hb)
  unfold resDifference
  rw [cell_split hu (fun r => restrictedRow X H g a b v j (m+r))
    (restrictedFrozen X H g a b v j m) (fun r => meanRow X H g a b (m+r)) m i v ℓ
    (cellMean X H g a b m)]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) (res_frozen_mean h hX hM hm hm' hu hv hv'
    hMX hB hw' hK hk a b i j)
  rw [resRowCost,mul_add]
  apply add_le_add
  · apply (abs_sum_card herr).trans
    rw [card_range]
    have := h.var_nonneg
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hu))
      (by unfold drift; positivity)
  · simpa only [card_range] using abs_sum_card hthaw

#print axioms res_full

#print axioms res_partial

end Erdos470.Elementary
end

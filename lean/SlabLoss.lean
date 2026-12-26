import WindowBounds

/-!
# Replacing the row weight by a reciprocal slab

The bounds allow empty slabs. The harmonic loss in the horizontal shift
comes from whole-integer endpoint errors.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H M A B m a b u d : ℕ} {F L : ℝ} {g : ℕ → ℝ}

theorem quotient_upper (d : ℕ) (hm : 0 < m) :
    (d:ℝ)/m ≤ (↑(d/m):ℝ)+1 := by
  rw [div_le_iff₀ (by positivity), add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := d) hm).le

def slabMass (d m : ℕ) := ∑ u ∈ slab d m, (u:ℝ)⁻¹

private lemma slab_count (d : ℕ) (hm : 0 < m) :
    (d:ℝ)/(m*(m+1):ℝ) - 1 ≤ ((slab d m).card:ℝ) ∧
    ((slab d m).card:ℝ) ≤ (d:ℝ)/(m*(m+1):ℝ) + 1 := by
  have hle : d/(m+1) ≤ d/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    exact (Nat.mul_le_mul_left _ (Nat.le_succ m)).trans (Nat.div_mul_le_self d _)
  rw [slab, Nat.card_Ioc, Nat.cast_sub hle]
  have h₁ := quotient_upper d hm
  have h₂ := quotient_upper d (m := m+1) (Nat.succ_pos m)
  have h₃ : (↑(d/m) : ℝ) ≤ d/m := Nat.cast_div_le
  have h₄ : (↑(d/(m+1)) : ℝ) ≤ d/((m+1:ℕ):ℝ) := Nat.cast_div_le
  rw [Nat.cast_add, Nat.cast_one] at h₂ h₄
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have he : (d:ℝ)/(m*((m:ℝ)+1)) = d/m - d/(m+1) := by field_simp; ring
  rw [he]
  constructor <;> linarith

private lemma slab_mass_bounds (hd : 0 < d) (hm : 0 < m) :
    1/((m:ℝ)+1) - m/d ≤ slabMass d m ∧ slabMass d m ≤ (m:ℝ)⁻¹ + (m+1)/d := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlo (u : ℕ) (hu : u ∈ slab d m) : (m:ℝ)/d ≤ (u:ℝ)⁻¹ := by
    have hp : 0 < (u:ℝ) := by exact_mod_cast slab_pos hu
    have hu' := (Nat.le_div_iff_mul_le hm).mp (mem_Ioc.mp hu).2
    have : (m:ℝ)*u ≤ d := by exact_mod_cast (by rwa [Nat.mul_comm] : m*u ≤ d)
    rw [← one_div, div_le_div_iff₀ hd' hp, one_mul]
    exact this
  have hhi (u : ℕ) (hu : u ∈ slab d m) : (u:ℝ)⁻¹ ≤ (m+1)/d := by
    have hp : 0 < (u:ℝ) := by exact_mod_cast slab_pos hu
    have hu' := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
    rw [← one_div, div_le_div_iff₀ hp hd', one_mul, mul_comm]
    exact_mod_cast hu'.le
  obtain ⟨hc₁,hc₂⟩ := slab_count d hm
  constructor
  · apply le_trans _ (sum_le_sum hlo)
    rw [sum_const, nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc₁
      (by positivity : 0 ≤ (m:ℝ)/d))
    field_simp
  · apply (sum_le_sum hhi).trans
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc₂ (by positivity : 0 ≤ ((m:ℝ)+1)/d)).trans_eq ?_
    field_simp

/-- A per-row bound on the discrepancy of the harmonic weights. -/
theorem slab_mass_error (hM : 1 ≤ M) (hm : m ∈ Ico M (2*M)) (hd : 0 < d) :
    |(m:ℝ)⁻¹ - slabMass d m| ≤ 1/(M:ℝ)^2 + 2*M/d := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  obtain ⟨hm₀,hm₁⟩ := mem_Ico.mp hm
  have hmp : 0 < m := hM.trans hm₀
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmp
  have hle : (M:ℝ) ≤ m := by exact_mod_cast hm₀
  have hhi : (m:ℝ)+1 ≤ 2*M := by exact_mod_cast hm₁
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hgap : (m:ℝ)⁻¹ - 1/(m+1) ≤ 1/(M:ℝ)^2 := by
    rw [show (m:ℝ)⁻¹-1/(m+1) = 1/(m*(m+1)) by field_simp; ring, sq]
    gcongr
    linarith
  obtain ⟨h₁,h₂⟩ := slab_mass_bounds hd hmp
  have h₃ := div_le_div_of_nonneg_right hhi hd'.le
  have h₄ := div_le_div_of_nonneg_right (show (m:ℝ) ≤ 2*M by linarith) hd'.le
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ 1/(M:ℝ)^2 by positivity]



theorem slab_mass_le (hM : 1 ≤ M) (hm : m ∈ Ico M (2*M)) (hd : 0 < d)
    (hsq : M^2 ≤ 2*d) : slabMass d m ≤ 6/(M:ℝ) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm₁ : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hinv := inv_anti₀ hM' (by exact_mod_cast (mem_Ico.mp hm).1 : (M:ℝ) ≤ m)
  have h₁ : 1/(M:ℝ)^2 ≤ 1/M := by field_simp; exact hm₁
  have hs : (M:ℝ)^2 ≤ 2*d := by exact_mod_cast hsq
  have h₂ : 2*(M:ℝ)/d ≤ 4/M := by field_simp; linarith
  have h₃ := (abs_le.mp (slab_mass_error hM hm hd)).1
  rw [← one_div (m:ℝ), ← one_div (M:ℝ)] at hinv
  rw [← one_div (m:ℝ)] at h₃
  linarith only [hinv,h₁,h₂,h₃,show 6/(M:ℝ) = 1/M + 1/M + 4/M by ring]

private lemma slab_first_move (hM : 1 ≤ M) (hm : M ≤ m)
    (ha : a ≤ A) (hu : u ∈ slab (a*X) m) :
    |(↑(a*X/m):ℝ)-u| ≤ A*(X:ℝ)/(M:ℝ)^2 := by
  have hm₀ := hM.trans hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm₀
  have hm₁ : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hhi := (mem_Ioc.mp hu).2
  have hlo := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
  have hu' : (a:ℝ)*X/(m+1) ≤ u := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)]
    exact_mod_cast hlo.le
  have hdiv : (↑(a*X/m):ℝ) ≤ a*(X:ℝ)/m := by
    rw [← Nat.cast_mul]
    exact Nat.cast_div_le
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hhi))]
  apply (sub_le_sub hdiv hu').trans
  rw [show (a:ℝ)*X/m - a*X/(m+1) = a*X/(m*(m+1)) by field_simp; ring, sq]
  gcongr
  linarith

private lemma slab_second_move (hb : b ≤ B) (hM : 0 < m)
    (hu : u ∈ slab (a*X) m) :
    |(↑(b*m):ℝ) - ↑(a*b*X/u)| ≤ B := by
  have hu₀ := slab_pos hu
  have he := (mem_slab hM hu₀).mp hu
  have hlo : b*m ≤ a*b*X/u := by
    rw [Nat.le_div_iff_mul_le hu₀, Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left b (show m*u ≤ a*X by
      rw [← he]; exact Nat.div_mul_le_self _ _))
    exact le_of_eq (by ring)
  have hhi : a*b*X/u ≤ b*(m+1) := by
    have hl := (Nat.div_lt_iff_lt_mul (Nat.succ_pos m)).mp (mem_Ioc.mp hu).1
    apply Nat.le_of_mul_le_mul_right _ hu₀
    calc
      _ ≤ a*b*X := Nat.div_mul_le_self _ _
      _ = b*(a*X) := by ring
      _ ≤ b*(u*(m+1)) := Nat.mul_le_mul_left _ hl.le
      _ = _ := by ring
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlo)),
    ← Nat.cast_sub hlo, Nat.cast_le]
  rw [Nat.mul_add, Nat.mul_one] at hhi
  omega



/-- Continuous mean replaced by the exact discrete mean over the product variable. -/
def meanRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  (m:ℝ)⁻¹ * plainCorr X H g (a*X/m) (b*m)

def meanBlock (X H M A B : ℕ) (g : ℕ → ℝ) :=
  ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), meanRow X H g a b m

private def slabRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  ∑ u ∈ slab (a*X) m, (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)

private lemma weighted_error {s : Finset ℕ} {G : ℕ → ℝ} {x y D C W : ℝ}
    (h₁ : |(m:ℝ)⁻¹ - ∑ u ∈ s, (u:ℝ)⁻¹| ≤ x)
    (h₂ : (∑ u ∈ s, (u:ℝ)⁻¹) ≤ y)
    (hC : |C| ≤ D) (hW : 0 ≤ W) (hG : ∀ u ∈ s, |C-G u| ≤ W) :
    |(m:ℝ)⁻¹*C - ∑ u ∈ s, (u:ℝ)⁻¹ * G u| ≤ x * D + y * W := by
  have h := (abs_nonneg _).trans h₁
  apply (abs_sub_le _ ((∑ u ∈ s, (u:ℝ)⁻¹)*C) _).trans
  apply add_le_add
  · rw [← sub_mul, abs_mul]
    exact mul_le_mul h₁ hC (abs_nonneg _) h
  · rw [sum_mul, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ hW)
    rw [sum_mul]
    refine sum_le_sum fun u hu => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hG u hu) (by positivity)

private lemma Window.slab_pair_loss (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (ha : a ∈ Icc 1 A) (hb : b ∈ Icc 1 B) :
    |∑ m ∈ Ico M (2*M), (meanRow X H g a b m - slabRow X H g a b m)| ≤
    (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M) +
    ((2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)) * (a:ℝ)⁻¹ := by
  have hmp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hxp : 0 < (X:ℝ) := by exact_mod_cast h.Xpos
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp ha
  have hp : 0 < a*X := Nat.mul_pos ha₁ h.Xpos
  have hs' := hs.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left X ha₁))
  have hv := h.var_nonneg
  let W := (2*(H:ℝ)+1) * (variation F L * (A*(X:ℝ)/(M:ℝ)^2+B))
  have hw : 0 ≤ W := by unfold W; positivity
  have he (m : ℕ) (hm : m ∈ Ico M (2*M)) :
      |meanRow X H g a b m - slabRow X H g a b m| ≤
      (1/(M:ℝ)^2 + 2*M/((a*X:ℕ):ℝ)) * ((2*(H:ℝ)+1)*F^4) + 6/M * W := by
    apply weighted_error (slab_mass_error hM hm hp) (slab_mass_le hM hm hp hs')
      (h.corr_bound _ _) hw
    intro u hu
    exact h.corr_move (add_le_add (slab_first_move hM (mem_Ico.mp hm).1 ha₂ hu)
      (slab_second_move (mem_Icc.mp hb).2 (hM.trans (mem_Ico.mp hm).1) hu))
  apply (abs_sum_card he).trans_eq
  rw [Nat.card_Ico, show 2*M-M=M by omega, Nat.cast_mul]
  unfold W
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha₁
  field_simp
  ring



/-- Total discretization cost in the integer change of variables. -/
theorem Window.mean_sub_slab (h : Window X H g F L) (hM : 1 ≤ M)
    (hs : M^2 ≤ 2*X) (hA : A ≤ X) (B : ℕ) :
    |meanBlock X H M A B g - slabSum X H M A B g| ≤ slabLoss X H M A B F L := by
  let C := (2*(H:ℝ)+1) * (6 * variation F L * (A*(X:ℝ)/(M:ℝ)^2+B) + F^4/M)
  let D := (2*(H:ℝ)+1) * F^4 * (2*(M:ℝ)^2/X)
  have hD : 0 ≤ D := by unfold D; positivity
  have hslab : slabSum X H M A B g =
      ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), slabRow X H g a b m :=
    h.slab_reindex hM A B
  rw [meanBlock,hslab]
  simp only [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a ∈ Icc 1 A, ∑ _b ∈ Icc 1 B, (C + D * (a:ℝ)⁻¹) := by
      refine sum_le_sum fun a ha => (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun b hb => h.slab_pair_loss hM hs ha hb
    _ = (A:ℝ)*B*C + B*D * ∑ a ∈ Icc 1 A, (a:ℝ)⁻¹ := by
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel,
        mul_add, sum_add_distrib, ← mul_sum]
      ring
    _ ≤ (A:ℝ)*B*C + B*D * logScale X :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (sum_reciprocals (by omega))
        (by positivity))
    _ = _ := by unfold C D slabLoss; ring

#print axioms slab_mass_error
#print axioms slab_mass_le
#print axioms Window.mean_sub_slab

end PrimeReduction.Lattice
end

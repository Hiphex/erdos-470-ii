module

public import Weird470.ShortGap

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}

open PrimeReduction.Cyclic
open scoped ComplexConjugate

variable {s c β T e : ℝ} {H u v p : ℕ}


variable {A B : ℕ} {P D : ℝ} {φ : ℕ → ℝ}

def chirp (X q : ℕ) (c β : ℝ) (i : ℕ) :=
  c*((q:ℝ)*i-X)^2/(2*X) + β*((q:ℝ)*i-X)

lemma chirp_increment (X q : ℕ) (c β : ℝ) (i j : ℕ) :
    inc (chirp X q c β) j = inc (chirp X q c β) i +
      c*(q:ℝ)^2/X*((j:ℝ)-i) := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_linear (X q : ℕ) (β : ℝ) (i : ℕ) :
    inc (chirp X q 0 β) i = β*q := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_shift (X q h : ℕ) (c β : ℝ) (i : ℕ) :
    inc (fun j => chirp X q c β (j+h) - chirp X q c β j) i =
      c*h*(q:ℝ)^2/X := by
  unfold chirp inc
  push_cast
  ring

lemma chirp_neg (X q A B : ℕ) (c β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q (-c) (-β) i)‖ =
      ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ := by
  have he (i : ℕ) : chirp X q (-c) (-β) i = -(chirp X q c β i) := by unfold chirp; ring
  simp only [he,phase_neg,← map_sum,Complex.norm_conj]

lemma chirp_rise (X q : ℕ) (c β : ℝ) (hc : 0 ≤ c)
    (hp : ((Ico A B).card:ℝ) ≤ 9*P) :
    Rise (Ico A B) (inc (chirp X q c β)) (c*(q:ℝ)^2/X) (c*(q:ℝ)^2/X*(9*P)) := by
  constructor
  · intro i _ j _ hij
    rw [chirp_increment X q c β i j]
    exact add_le_add_right (le_mul_of_one_le_right (by positivity)
      (by rw [le_sub_iff_add_le,add_comm]; exact_mod_cast hij)) _
  · intro i hi j hj hij
    rw [chirp_increment X q c β i j]
    rw [Nat.card_Ico] at hp
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ hp
    rw [sub_le_iff_le_add]
    obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
    obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
    exact_mod_cast (by omega : j ≤ B-A+i)

lemma Grid.second_calc (g : Grid X s) (hD : 0 < D) (hP : 0 < P)
    (hu : D*s^8 ≤ 1) (hd : s^8 ≤ D*P) :
    (2 + D^2*(9*P))*(11/D) ≤ P/s^5 := by
  have hs := g.pos
  have h₁ : 22/D ≤ 22*(P/s^8) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hD (by positivity)]
    linarith only [hd]
  have h₂ : 99*D*P ≤ 99*(P/s^8) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hP.le]
  have h₃ : (2+D^2*(9*P))*(11/D) = 22/D+99*D*P := by field_simp; ring
  rw [h₃]
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  field_simp
  linarith only [g.step (by decide : 1 ≤ 3)]

lemma Grid.second_low (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ c*s)
    (hq : q ∈ Icc 1 (upto X)) :
    s^8 ≤ √(c*(q:ℝ)^2/X)*((H:ℝ)/q) := by
  have hs := g.pos
  have hx := g.base
  have hp := (mem_Icc.mp hq).1
  have hc' : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hc) hs.le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),div_pow]
  have he : c*(q:ℝ)^2/X * ((H:ℝ)^2/(q:ℝ)^2) = c*(H:ℝ)^2/X := by field_simp
  rw [he,le_div_iff₀ (by positivity),← g.full,← pow_mul,← pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl 2) hc'.le)
  rw [← pow_mul,show 665*2 = 1+1329 by decide,pow_add s 1 1329,pow_one,← mul_assoc]
  exact (pow_le_pow_right₀ g.one (by decide : 8*2+1000 ≤ 1329)).trans
    (le_mul_of_one_le_left (by positivity) hc)

lemma Grid.second_chirp_pos (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ c*s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hu : c*(q:ℝ)^2/X*s^16 ≤ 1) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  let D := √(c*(q:ℝ)^2/X)
  let P := (H:ℝ)/q
  have hs := g.pos
  have hx := g.base
  have hq' := (mem_Icc.mp hq).1
  have hc' : 0 < c := pos_of_mul_pos_left (zero_lt_one.trans_le hc) hs.le
  have hD : 0 < D := by unfold D; positivity
  have hP : 0 < P := lt_of_lt_of_le (by positivity : 0 < s^45) (g.shift_upper hl hq)
  have he : D^2 = c*(q:ℝ)^2/X := Real.sq_sqrt (by positivity)
  have hu' : D*s^8 ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,he,← pow_mul,one_pow]
    exact hu
  have hd := (le_mul_of_one_le_right hD.le (one_le_pow₀ g.one (n:=8))).trans hu'
  have hr := chirp_rise X q c β hc'.le hp
  rw [← he] at hr
  have ha := second_simple hD hd (by positivity) (by norm_num) le_rfl (unit_amp _) hr hp
  simp only [one_mul,mul_one,mul_zero,zero_mul,add_zero] at ha
  exact ha.trans (g.second_calc hD hP hu' (g.second_low hl hc hq))

lemma Grid.second_chirp (g : Grid X s) (hl : s^665 ≤ H) (hc : 1 ≤ |c| * s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hu : |c| * (q:ℝ)^2/X*s^16 ≤ 1) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  rcases le_total 0 c with hc'|hc'
  · rw [abs_of_nonneg hc'] at hc hu
    exact g.second_chirp_pos hl hc hq hp hu β
  · rw [abs_of_nonpos hc'] at hc hu
    rw [← chirp_neg]
    exact g.second_chirp_pos hl hc hq hp hu (-β)

lemma Grid.shift_calc (g : Grid X s) (hp : s^45 ≤ P) :
    4*(9*P)*(9*P/⌊s^14⌋₊ + 4/(1/s^34)) ≤ (P/s^5)^2 := by
  have hs := g.pos
  have hP := lt_of_lt_of_le (by positivity : 0 < s^45) hp
  have hh : s^11 ≤ (⌊s^14⌋₊:ℝ) := by
    have h₁ : s^11 + 1 ≤ s^14 := by
      rw [show 14 = 11+3 by decide,pow_add]
      nlinarith only [g.step (by decide : 1 ≤ 11),g.step (by decide : 1 ≤ 3)]
    linarith only [h₁,Nat.lt_floor_add_one (s^14)]
  have ha := div_le_div_of_nonneg_left (by positivity : 0 ≤ 9*P) (by positivity) hh
  have hb : 4/(1/s^34) ≤ 4*P/s^11 := by
    rw [div_div_eq_mul_div,div_one,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left hp (by norm_num)
  apply (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity : 0 ≤ 4*(9*P))).trans
  rw [← add_div]
  field_simp
  linarith only [g.large]

lemma Grid.chirp_sum (g : Grid X s) (hl : s^665 ≤ H)
    (hc : 1 ≤ |c| * s) (hc' : |c| ≤ s)
    (hq : q ∈ Icc 1 (upto X)) (hp : ((Ico A B).card:ℝ) ≤ 9*((H:ℝ)/q))
    (hn : q ∉ closeShift X s c) (β : ℝ) :
    ‖∑ i ∈ Ico A B, phase (chirp X q c β i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  by_cases he : |c| * (q:ℝ)^2/X*s^16 ≤ 1
  · exact g.second_chirp hl hc hq hp he β
  have hs := g.pos
  have hx := g.base
  have hlo := g.shift_upper hl hq
  have hK := Nat.floor_pos.mpr (one_le_pow₀ g.one (n:=14))
  have hK' : (⌊s^14⌋₊:ℝ) ≤ 9*((H:ℝ)/q) := by
    apply (Nat.floor_le (by positivity)).trans
    exact ((pow_le_pow_right₀ g.one (by decide : 14 ≤ 45)).trans hlo).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ (g.shift_calc hlo)
  apply shift_phase A B (chirp X q c β) hK hp hK' (by positivity)
  intro h hh
  have h₀ := (mem_Ico.mp hh).1
  have h₁ : 1/s^34 ≤ quadStep X c h q := by
    rw [quadStep]
    calc
      _ ≤ 1/s^16 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ g.one (by decide))
      _ ≤ |c| * (q:ℝ)^2/X := (div_le_iff₀ (by positivity)).mpr (not_le.mp he).le
      _ ≤ _ := by
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast h₀)
  have h₃ : q ∉ near X s (quadStep X c h) := fun h' =>
    hn (mem_biUnion.mpr ⟨h,hh,h'⟩)
  have ha : |c*h*(q:ℝ)^2/X| = quadStep X c h q := by simp [abs_mul,abs_div,quadStep]
  exact progression_arc _ _ _ (chirp_shift X q h c β) (by positivity)
    ((g.spaced_quad hc' hh).gap g hq h₃ ha h₁ le_rfl)


end Transfer
end Erdos470.Elementary
end

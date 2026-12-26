module

public import Weird470.ShortNear
public import Weird470.HSecond
public import Weird470.HShift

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


variable {m r : ℕ} {f : ℕ → ℝ} {x : ℝ}

lemma Spaced.gap (h : Spaced X s f) (g : Grid X s) (hq : q ∈ Icc 1 (upto X))
    (he : q ∉ near X s f) (hx : |x| = f q)
    (h₁ : δ ≤ f q) (h₂ : δ ≤ 1/s^34) :
    δ ≤ |x - (round x:ℝ)| := by
  by_cases hm : round x = 0
  · simpa [hm,hx] using (h₁.trans_eq hx.symm : δ ≤ |x|)
  have hp : 1 ≤ (round x).natAbs := Nat.pos_of_ne_zero (mt Int.natAbs_eq_zero.mp hm)
  have hc : ((round x).natAbs:ℝ) = |(round x:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_contra! h'
  apply he
  apply h.bad g hq hp
  rw [hc,← hx]
  exact (abs_abs_sub_abs_le_abs_sub x (round x:ℝ)).trans (h'.le.trans h₂)

lemma unit_amp (t : Finset ℕ) : Amp t (fun _ => 1) 1 0 := by
  constructor <;> intros <;> simp

lemma progression_arc (a b : ℕ) (φ : ℕ → ℝ) (hx : ∀ i, inc φ i = x)
    (hδ : 0 < δ) (h : δ ≤ |x - (round x:ℝ)|) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖ ≤ 4/δ := by
  have he : ∀ i, residue φ (round x) i = x - (round x:ℝ) := fun i => by rw [residue,hx]
  have hr : Arc (Ico a b) (residue φ (round x)) δ := by
    constructor
    · intro i _
      rw [he]
      exact ⟨h,abs_sub_round x⟩
    · intro i _ j _
      rw [he,he,← sq]
      exact sq_pos_of_ne_zero (abs_pos.mp (hδ.trans_le h))
    · intro i _ j _ _
      rw [he,he]
  simpa using arc_bound hδ (by norm_num) le_rfl (unit_amp _) hr

def lineStep (β : ℝ) (q : ℕ) := |β| * q
def quadStep (X : ℕ) (c : ℝ) (h q : ℕ) := |c| * h * (q:ℝ)^2 / X
def shifts (s : ℝ) := Ico 1 ⌊s^14⌋₊
def closeShift (X : ℕ) (s c : ℝ) :=
  (shifts s).biUnion fun h => near X s (quadStep X c h)

lemma Grid.spaced_line (g : Grid X s) (hH : (H:ℝ) ≤ s^667)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) : Spaced X s (lineStep β) := by
  have hs := g.pos
  have hx := g.base
  have hh : |β| * s^331 ≤ 1 := by
    have he : |β| * X ≤ s * s^667 :=
      ((le_div_iff₀ (by positivity)).mp hb).trans
        ((mul_le_mul_of_nonneg_right ht (by positivity)).trans
          (mul_le_mul_of_nonneg_left hH hs.le))
    rw [← g.full] at he
    have ha : s*s^667 ≤ s^669 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ g.one (by decide)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < s^669)
    rw [mul_assoc,← pow_add,one_mul]
    exact he.trans ha
  constructor
  · intro q _
    unfold lineStep
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) hh
  · intro q r _
    exact le_of_eq (by unfold lineStep; ring)

lemma Grid.q_le (g : Grid X s) (hq : q ∈ Icc 1 (upto X)) : (q:ℝ) ≤ s^620 :=
  (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans g.level

lemma Grid.spaced_quad (g : Grid X s) (hc : |c| ≤ s)
    {h : ℕ} (hh : h ∈ shifts s) : Spaced X s (quadStep X c h) := by
  have hs := g.pos
  have hx := g.base
  have hu : (h:ℝ) ≤ s^14 := (Nat.cast_le.mpr (mem_Ico.mp hh).2.le).trans (Nat.floor_le (by positivity))
  constructor
  · intro q hq
    have he : |c| * h * q * s^331 ≤ (X:ℝ) := by
      rw [← g.full]
      apply le_trans _ (pow_le_pow_right₀ g.one (by decide : 966 ≤ 1000))
      have he : s*s^14*s^620*s^331 = s^966 := by ring
      rw [← he]
      gcongr
      exact g.q_le hq
    rw [quadStep,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) q)]
  · intro q r hqr
    unfold quadStep
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hqr)
      (by positivity : 0 ≤ |c| * h * q * r)]

lemma Grid.close_sum (g : Grid X s) (hc : |c| ≤ s) :
    (∑ q ∈ closeShift X s c, (q:ℝ)⁻¹) ≤ 1/s^18 := by
  have hs := g.pos
  have ht : ((shifts s).card:ℝ) ≤ s^14 := by
    rw [shifts,Nat.card_Ico]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  apply (reciprocal_union (shifts s) (fun h => near X s (quadStep X c h))).trans
  apply (sum_le_sum (s:=shifts s) (fun h hh => (g.spaced_quad hc hh).near_sum g)).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1/s^32)).trans_eq (by field_simp)

lemma Grid.shift_upper (g : Grid X s) (hl : s^665 ≤ H) (hq : q ∈ Icc 1 (upto X)) :
    s^45 ≤ (H:ℝ)/q := by
  have hs := g.pos
  have hp := (mem_Icc.mp hq).1
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (g.q_le hq) (by positivity : 0 ≤ s^45)).trans
    (by rw [← pow_add]; exact hl)

lemma Grid.linear_sum (g : Grid X s) (hl : s^665 ≤ H) (hh : (H:ℝ) ≤ s^667)
    (ht : T ≤ s) (hb : |β| ≤ T*H/X) (hb' : s^10 ≤ |β| * H)
    (hq : q ∈ Icc 1 (upto X)) (he : q ∉ near X s (lineStep β))
    (a b : ℕ) (φ : ℕ → ℝ) (hx : ∀ i, inc φ i = β*q) :
    ‖∑ i ∈ Ico a b, phase (φ i)‖ ≤ ((H:ℝ)/q)/s^5 := by
  have hs := g.pos
  have hp := (mem_Icc.mp hq).1
  have hH := lt_of_lt_of_le (by positivity : 0 < s^665) hl
  have h₁ : s^10 / ((H:ℝ)/q) ≤ lineStep β q := by
    rw [lineStep,div_div_eq_mul_div,div_le_iff₀ hH,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb' (by positivity)
  have h₂ : s^10 / ((H:ℝ)/q) ≤ 1/s^34 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact (pow_le_pow_right₀ g.one (by decide : 10+34 ≤ 45)).trans (g.shift_upper hl hq)
  have hg := (g.spaced_line hh ht hb).gap g hq he
    (show |β*q| = lineStep β q by simp [lineStep,abs_mul]) h₁ h₂
  apply (progression_arc a b φ hx (by positivity) hg).trans
  have h₃ := g.step (by decide : 1 ≤ 5)
  field_simp
  linarith only [h₃]

end Transfer
end Erdos470.Elementary
end

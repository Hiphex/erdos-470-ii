module

public import Weird470.ShortEnvelope
public import Weird470.VarianceTarget
public import Weird470.WaveLink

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

open Erdos470.Smoothing PrimeReduction.Lattice

variable {A B U : ℕ}


/-- Parameters for the triangular average on the narrow intervals. -/
structure SmoothingRange (X H A B : ℕ) (e : ℝ) : Prop where
  eps : 0 < e
  scale : Scale X H A
  span : LocalRange X H (X-3*H-1) (X+3*H) (e/2)
  room : 8*H ≤ X
  length : 0 < H
  start : (X:ℝ)^(0.33:ℝ) ≤ B
  pos : 0 < B
  two : 2*B ≤ A+2
  three : A+1 ≤ 3*B
  rate : 384/(B:ℝ) ≤ 10^8*(H:ℝ)/X

def smooth (X H A B : ℕ) := test X H A (triangle B)

lemma SmoothingRange.kernel (h : SmoothingRange X H A B e) :
    Kernel A (triangle B) := triangle_kernel h.pos h.two h.three

lemma SmoothingRange.window (h : SmoothingRange X H A B e) :
    Window X (3*H) (smooth X H A B) 192 (384/B) :=
  test_window h.scale (by have := h.length; have := h.room; omega) h.pos h.two h.three

lemma Grid.prepare (g : Grid X s) (h : onScale X H e) (_he : 0 < e) (he' : e ≤ 0.001) :
    LocalRange X H (X-3*H-1) (X+3*H) (e/2) := by
  have h₁ : (X:ℝ)^(0.665:ℝ) ≤ H :=
    (rpow_le_rpow_of_exponent_le g.base.le (show (0.665:ℝ)≤2/3-e by linarith)).trans h.1
  have h₂ : 1 ≤ H := by
    exact_mod_cast (one_le_rpow g.base.le (by norm_num : (0:ℝ) ≤ 0.665)).trans h₁
  exact ⟨h₁,h.2,by omega,by omega,by omega⟩

lemma Grid.core_width (g : Grid X s) (h : LocalRange X H u v e) :
    Transfer.width X H ≤ H := by
  have hx := g.base
  have hh : (X:ℝ)^((1:ℝ)/2) ≤ H :=
    (rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1:ℝ)/2 ≤ 0.665)).trans h.lower
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  rw [← rpow_mul_natCast (by positivity),show ((1:ℝ)/2)*((2:ℕ):ℝ) = 1 by norm_num,
    rpow_one] at hsq
  have h₂ : X ≤ H*H := by simpa [pow_two] using (show X ≤ H^2 by exact_mod_cast hsq)
  have hp : 0 < H := by exact_mod_cast g.width h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*H by positivity)
  apply (Nat.mul_div_le X (1000*H)).trans
  rw [mul_assoc]
  omega

lemma Grid.base_width (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    (X:ℝ)^(0.33:ℝ) ≤ radius X H ∧
    384/(radius X H:ℝ) ≤ 10^8*(H:ℝ)/X := by
  let B := radius X H
  have hx := g.base
  have hw := g.width h
  have hs := g.pos
  have hh : 0 < H := by exact_mod_cast hw
  have hb : 0 < B := by unfold B radius; omega
  have hupper : (X:ℝ) ≤ 3000*H*B := by
    have hd : X < 1000*H*(Transfer.width X H + 1) := Nat.lt_mul_div_succ X (by positivity)
    have h₂ : Transfer.width X H+1 ≤ 3*B := by unfold B radius; omega
    have h₃ := hd.le.trans (Nat.mul_le_mul_left (1000*H) h₂)
    rw [show 1000*H*(3*B) = 3000*H*B by ring] at h₃
    exact_mod_cast h₃
  constructor
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3000*H by positivity)
    apply le_trans _ hupper
    have hr : s = ruler X := by
      apply (pow_left_inj₀ hs.le (by unfold ruler; positivity) (by decide : 1000 ≠ 0)).mp
      rw [g.full,ruler_full]
    rw [show (X:ℝ)^(0.33:ℝ) = s^330 by rw [hr,ruler_pow]; norm_num,← g.full,
      show 1000 = 3+667+330 by decide,pow_add,pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith only [g.step (by decide : 1 ≤ 3)]) (g.high h he)
      (by positivity) (by positivity)) (by positivity)
  · change 384/(B:ℝ) ≤ _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) X]

theorem smoothing_range (g : Grid X s) (h : onScale X H e) (he : 0 < e) (he' : e ≤ 0.001) :
    SmoothingRange X H (width X H) (radius X H) e := by
  have hr := g.prepare h he he'
  have he₂ := (half_pos he).le
  have hh := g.fits hr he₂
  have hw := g.core_width hr
  have hp : 0 < H := by exact_mod_cast g.width hr
  obtain ⟨hb,hd⟩ := g.base_width hr he₂
  refine ⟨he,⟨g.base,hw,by omega,?_,?_⟩,hr,hh,hp,hb,by unfold radius; omega,
    by unfold radius; omega,by unfold radius; omega,hd⟩
  · have hq : ⌊(X:ℝ)^((1:ℝ)/16)⌋₊ ≤ H := Nat.floor_le_of_le
      ((rpow_le_rpow_of_exponent_le g.base.le (by norm_num : (1:ℝ)/16 ≤ 0.665)).trans hr.lower)
    omega
  · exact (rpow_le_rpow_of_exponent_le g.base.le
      (by norm_num : (1:ℝ)/4 ≤ 0.33)).trans
      (hb.trans (Nat.cast_le.mpr (by unfold radius; omega)))

lemma SmoothingRange.toIoc (h : SmoothingRange X H A B e) :
    outer X H = Ioc (X-3*H-1) (X+3*H) := by
  have hw := h.room
  have hp := h.length
  ext n
  simp only [outer,mem_Icc,mem_Ioc]
  omega

lemma SmoothingRange.shift (h : SmoothingRange X H A B e) {i : ℕ} (hi : i ∈ range (A+1)) :
    LocalRange X H (X-2*H-i-1) (X+2*H-i) (e/2) ∧
    shifted X H i = Ioc (X-2*H-i-1) (X+2*H-i) := by
  rw [shifted_eq h.scale hi]
  have hw := h.room
  have hp := h.length
  have ha := h.scale.width
  rw [mem_range] at hi
  refine ⟨⟨h.span.lower,h.span.upper,by omega,by omega,by omega⟩,?_⟩
  ext n
  simp only [mem_Icc,mem_Ioc]
  omega


end Transfer
end Erdos470.Elementary
end

module

public import Weird470.ShortQuad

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


lemma Grid.upto_pos (g : Grid X s) : 1 ≤ upto X :=
  Nat.floor_pos.mpr (Real.one_le_rpow g.base.le (by norm_num))

lemma Grid.fits (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    8*H ≤ X := by
  have hs := g.pos
  have hu : 8*(H:ℝ) ≤ X := by
    rw [← g.full,show 1000 = 333+667 by decide,pow_add]
    exact mul_le_mul (by linarith only [g.step (by decide : 1 ≤ 333)])
      (g.high h he) (by positivity) (by positivity)
  exact_mod_cast hu

lemma Grid.width (g : Grid X s) (h : LocalRange X H u v e) : 0 < (H:ℝ) :=
  (pow_pos g.pos 665).trans_le (g.low h)

lemma Grid.start (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e)
    {n : ℕ} (hn : n ∈ Ioc u v) : X ≤ 2*n ∧ n ≤ 2*X := by
  have hh := g.fits h he
  have hl := h.left
  have hr := h.right
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  omega

lemma Grid.include (g : Grid X s) (h : LocalRange X H u v e) (he : 0 ≤ e) :
    Ioc u v ⊆ sample X := by
  intro n hn
  have hx : 2 ≤ X := by exact_mod_cast g.base
  obtain ⟨h₁,h₂⟩ := g.start h he hn
  exact mem_Ioc.mpr ⟨by omega, h₂.trans (by rw [sq]; gcongr)⟩

lemma LocalRange.length (h : LocalRange X H u v e) : (v:ℝ)-u ≤ 8*H := by
  have hl := h.left
  have hr := h.right
  rw [sub_le_iff_le_add]
  exact_mod_cast (by omega : v ≤ 8*H+u)

lemma LocalRange.card (h : LocalRange X H u v e) : ((Ioc u v).card:ℝ) = (v:ℝ)-u := by
  rw [Nat.card_Ioc,Nat.cast_sub h.order]

def progSeg (u v q : ℕ) := (Ioc u v).filter (q ∣ ·)
def steps (u v q : ℕ) := Ico (u/q+1) (v/q+1)

lemma map_seg {V : Type} [AddCommMonoid V] (f : ℕ → V) (hq : 1 ≤ q) :
    (∑ n ∈ progSeg u v q, f n) = ∑ i ∈ steps u v q, f (q*i) := by
  symm
  refine sum_bij (fun i _ => q*i) ?_ (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_left hq hij) ?_
    (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    rw [progSeg,mem_filter,mem_Ioc]
    rw [Nat.mul_comm]
    exact ⟨⟨(Nat.div_lt_iff_lt_mul hq).mp hl,(Nat.le_div_iff_mul_le hq).mp (by omega)⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨hi,t,rfl⟩ := mem_filter.mp hn
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hi
    rw [Nat.mul_comm] at hl hr
    have hu := (Nat.div_lt_iff_lt_mul hq).mpr hl
    have hv := (Nat.le_div_iff_mul_le hq).mpr hr
    exact ⟨t,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩

lemma steps_card (u v q : ℕ) :
    (steps u v q).card = v/q-u/q := by
  rw [steps,Nat.card_Ico]
  omega

lemma progSeg_card (u v : ℕ) (hq : 1 ≤ q) :
    (progSeg u v q).card = (steps u v q).card := by
  simpa using (map_seg (u:=u) (v:=v) (fun _ => (1:ℕ)) hq)

lemma nat_mod_le (n : ℕ) (hq : 1 ≤ q) : (n:ℝ)/q ≤ (↑(n/q):ℝ)+1 := by
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ n hq).le

lemma prog_diff (hu : u ≤ v) (hq : 1 ≤ q) :
    |((progSeg u v q).card:ℝ) - ((Ioc u v).card:ℝ)/q| ≤ 1 := by
  rw [progSeg_card _ _ hq,steps_card,Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right hu),
    Nat.cast_sub hu,sub_div]
  apply abs_le.mpr
  constructor <;> linarith only [nat_mod_le u hq,nat_mod_le v hq,
    (Nat.cast_div_le (α:=ℝ) (m:=u) (n:=q)), (Nat.cast_div_le (α:=ℝ) (m:=v) (n:=q))]

lemma Grid.step_card (g : Grid X s) (h : LocalRange X H u v e)
    (hq : q ∈ Icc 1 (upto X)) : ((steps u v q).card:ℝ) ≤ 9*((H:ℝ)/q) := by
  have hd := (abs_le.mp (prog_diff h.order (mem_Icc.mp hq).1)).2
  rw [progSeg_card _ _ (mem_Icc.mp hq).1,h.card] at hd
  have hlo := g.shift_upper (g.low h) hq
  have hua := div_le_div_of_nonneg_right h.length (Nat.cast_nonneg (α:=ℝ) q)
  rw [mul_div_assoc] at hua
  linarith only [hd,hua,hlo,g.step (by decide : 1 ≤ 45)]

end Transfer
end Erdos470.Elementary
end

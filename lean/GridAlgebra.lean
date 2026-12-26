import BlockAlgebra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Row truncation and finite hyperbola costs

The retained rows begin at H/d. A common set of frequency cutoffs
works across all dyadic blocks.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def bandParams (W d J : ℝ) : Parameters where
  T := d^2
  Ω := d^2
  freq := J*d
  chirpFreq := J*W^2000
  denom := ⌊W^201⌋₊
  num := ⌊W^401⌋₊
  offset := ⌊W^602⌋₊

def wideRows (N H : ℕ) [NeZero N] (d : ℝ) :=
  (gridRows N H).filter fun u => (H:ℝ)/d ≤ u.val

variable {N : ℕ} [NeZero N] {X H M A B ℓ K : ℕ} {q J a b d R L W : ℝ}

theorem wideRows_sub : wideRows N H d ⊆ gridRows N H := filter_subset _ _

theorem wideRows_card : ((wideRows N H d).card:ℝ) ≤ 2*(H:ℝ) := by
  have h : (wideRows N H d).card ≤ (Icc 1 (2*H)).card := by
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective N).injOn
    exact fun _ hu => mem_Icc.mpr (mem_gridRows.mp (wideRows_sub hu))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem discarded_card (hd : 0 < d) :
    ((gridRows N H \ wideRows N H d).card:ℝ) ≤ H/d := by
  have h : (gridRows N H \ wideRows N H d).card ≤ (Icc 1 ⌊(H:ℝ)/d⌋₊).card := by
    apply card_le_card_of_injOn ZMod.val _ (ZMod.val_injective N).injOn
    intro u hu
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hu
    have he : (u.val:ℝ) ≤ H/d :=
      (le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hg,h⟩)))
    exact mem_Icc.mpr ⟨(mem_gridRows.mp hg).1, Nat.le_floor he⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem wideRows_harmonic (hX : H ≤ X) :
    ∑ u ∈ wideRows N H d, (u.val:ℝ)⁻¹ ≤ logScale X :=
  (sum_injective_nat (f := fun i => (i:ℝ)⁻¹) ZMod.val
    (t := Icc 1 (2*H)) (fun _ hu => mem_Icc.mpr (mem_gridRows.mp (wideRows_sub hu)))
    (ZMod.val_injective N).injOn (fun _ _ => by positivity)).trans (sum_reciprocals (by omega))

private lemma exp_constant : Real.exp (4*Real.pi) ≤ 10^8 := by
  calc
    _ ≤ Real.exp ((16:ℕ)*1) := by
      rw [Real.exp_le_exp]
      push_cast
      linarith [Real.pi_lt_four]
    _ = Real.exp 1 ^ 16 := Real.exp_nat_mul 1 16
    _ ≤ 3^16 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    _ ≤ _ := by norm_num

namespace CellScale

variable (h : CellScale X H M A B ℓ K q J a b d R L)
include h

theorem row_width : 2*M/(X:ℝ)*B ≤ 16*q := by
  have hx := h.xp
  have hm := h.mp
  have hb := h.bp
  apply (mul_le_mul_of_nonneg_left h.Bup (by positivity : 0 ≤ 2*M/(X:ℝ))).trans
  rw [show 2*M/(X:ℝ)*(8*b) = 16*(b*M)/X by ring, h.bm, ← h.qx]
  exact le_of_eq (by field_simp)

omit [NeZero N] in
theorem row_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    rowLoss N B (2*M/(X:ℝ)) 192 L (J*d) ≤ 10^25 * (q/d) := by
  have hq := h.qpos
  have hd := h.dp
  have hJ := h.Jp
  have hy := h.yp
  have hn := hy.trans_le hlo
  have hL := h.Lip
  have ht : (2*192*L)/(4*(J*d)/N) ≤ 10^10 / d := by
    rw [div_div_eq_mul_div]
    calc
      _ ≤ 2*192*(10^6*q)*(65*H)/(4*(J*d)) := by
        have := h.Lupper
        gcongr
      _ = (2*192*10^6*65/4)/d := by rw [h.Jy]; field_simp
      _ ≤ _ := by gcongr; norm_num
  have hr : J*d/(N:ℝ) ≤ 1/d := by
    calc
      _ ≤ J*d/(H:ℝ) := by gcongr
      _ = q*d := by rw [h.Jy]; field_simp
      _ ≤ (1/d^2)*d := mul_le_mul_of_nonneg_right h.relative hd.le
      _ = _ := by field_simp
  have ht' : ((2*192*L)/(4*(J*d)/N))^2 ≤ 10^20/d := by
    apply (pow_le_pow_left₀ (by positivity) ht 2).trans
    rw [div_pow, ← pow_mul, show 10*2=20 by norm_num]
    exact div_le_div_of_nonneg_left (by positivity) hd (le_self_pow₀ h.dlarge (by norm_num))
  have hp := Real.pi_pos
  unfold rowLoss
  calc
    _ ≤ 16*q*(10^20/d) + 16*q*(2*4*(1/d))*192^4 := by
      have := h.row_width
      have := Real.pi_lt_four.le
      gcongr
    _ = (16*10^20 + 16*2*4*192^4)*(q/d) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem grid_cost (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    gridLoss (gridRows N H) (wideRows N H d) B (2*M/(X:ℝ)) 192 L (J*d) ≤
      10^26*(J/d) := by
  have hq := h.qpos
  have hd := h.dp
  have hJ := h.Jp
  have hp := Real.pi_pos
  have hv : 0 ≤ rowLoss N B (2*M/(X:ℝ)) 192 L (J*d) := by
    unfold rowLoss
    positivity
  unfold gridLoss
  calc
    _ ≤ H/d * (16*q*192^4) + 2*H * (10^25*(q/d)) := by
      have := h.row_width
      have := h.row_cost hlo hhi
      have := discarded_card (N := N) (H := H) hd
      have := wideRows_card (N := N) (H := H) (d := d)
      gcongr
    _ = (16*192^4 + 2*10^25)*(J/d) := by rw [h.Jy]; ring
    _ ≤ _ := by gcongr; norm_num



private lemma background (hX : H ≤ X) :
    (2*A*B/d^2) * (∑ u ∈ wideRows N H d, (u.val:ℝ)⁻¹) * 192^4 ≤
      10^13*(J/d) := by
  have hd := h.dp
  have hJ := h.Jp
  have hu := (wideRows_harmonic (N := N) (d := d) hX).trans h.log
  have hv := h.area
  rw [mul_assoc 2]
  calc
    _ ≤ (2*(64*J)/d^2)*d*192^4 := by
      have hs : 0 ≤ ∑ u ∈ wideRows N H d, (u.val:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
      gcongr
    _ = (2*64*192^4)*(J/d) := by field_simp
    _ ≤ _ := by gcongr; norm_num

omit h in
private lemma strip_width (hW : 1 ≤ W) (hd : d = W^100) :
    ((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (1/W^1000)^2 ≤ 9/d := by
  have hw := zero_lt_one.trans_le hW
  have hu (n : ℕ) : 2*(⌊W^n⌋₊:ℝ)+1 ≤ 3*W^n := by
    linarith only [Nat.floor_le (by positivity : 0 ≤ W^n), one_le_pow₀ (n := n) hW]
  calc
    _ ≤ (W^201*(3*W^401)) * (3*W^602) * (1/W^1000)^2 := by
      have := Nat.floor_le (by positivity : 0 ≤ W^201)
      have := hu 401
      have := hu 602
      gcongr
    _ = 9 / W^796 := by field_simp; ring
    _ ≤ _ := by
      rw [hd]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hW (by norm_num : 100 ≤ 796))

omit [NeZero N] in
private lemma strip_cost (hW : 1 ≤ W) (hde : d = W^100) (hhi : (N:ℝ) ≤ 65*H) :
    2*M/(X:ℝ) * B * (((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
      (Real.exp (4*Real.pi) * ((1/W^1000)^2 * (N * 192^2)))) ≤ 10^19*(J/d) := by
  have hq := h.qpos
  have hJ := h.Jp
  have hd := h.dp
  have he := Real.exp_pos (4*Real.pi)
  calc
    _ = 2*M/(X:ℝ)*B * ((((⌊W^201⌋₊:ℝ)*(2*(⌊W^401⌋₊:ℝ)+1)) * (2*(⌊W^602⌋₊:ℝ)+1) *
          (1/W^1000)^2) * (Real.exp (4*Real.pi) * (N * 192^2))) := by ring
    _ ≤ 16*q * (9/d * (10^8 * (65*H * 192^2))) := by
      have := h.row_width
      have := strip_width hW hde
      have := exp_constant
      gcongr
    _ = (16*9*10^8*65*192^2)*(J/d) := by rw [h.Jy]; ring
    _ ≤ _ := by gcongr; norm_num

theorem hyper_cost (hX : H ≤ X) (hW : 1 ≤ W) (hde : d = W^100)
    (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    N * hyperLoss (bandParams W d J) (gridRows N H) (wideRows N H d)
      A B (2*M/(X:ℝ)) 192 L (1/W^1000) ≤ 10^40*(H*J/d) := by
  have hJ := h.Jp
  have hd := h.dp
  apply (mul_le_mul_of_nonneg_left (add_le_add (h.grid_cost hlo hhi)
    (add_le_add (h.background (N := N) hX) (h.strip_cost hW hde hhi))) (Nat.cast_nonneg N)).trans
  calc
    _ ≤ 65*H * (10^26*(J/d) + (10^13*(J/d) + 10^19*(J/d))) := by gcongr
    _ = (65*(10^26 + (10^13 + 10^19))) * (H*J/d) := by ring
    _ ≤ _ := by gcongr; norm_num

theorem total_cost (hX : H ≤ X) (hW : (10:ℝ)^6 ≤ W) (hde : d = W^100)
    (hlo : (H:ℝ) ≤ N) (hhi : (N:ℝ) ≤ 65*H) :
    blockCost (bandParams W d J) (wideRows N H d) X H M A B ℓ K 192 L (1/W^1000) ≤
      ((H:ℝ)/W^15)^4 := by
  have hw : 1 ≤ W := by linarith only [hW]
  have hp := zero_lt_one.trans_le hw
  have hd := h.dp
  have hJ := h.Jp
  have hconstant : (130:ℝ)*10^40 ≤ W^40 := by
    calc
      _ ≤ ((10:ℝ)^6)^8 := by norm_num
      _ ≤ W^8 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ hw (by norm_num)
  have ht := h.hyper_cost hX hw hde hlo hhi
  unfold blockCost
  calc
    _ ≤ 10*(X:ℝ)*H * (4*(10^40*(H*J/d) + 10^40*(H*J/d) + 10^40*(H*J/d)) +
        10^40*(H*J/d)) := by
      have := h.cell_cost
      have := h.slab_cost
      have := h.shift_cost
      gcongr
    _ = 130*10^40 * ((X:ℝ)*H*H*J/d) := by ring
    _ ≤ W^40 * ((X:ℝ)*H*H*J/d) := by gcongr
    _ = _ := by
      have he : (X:ℝ)*H*H*J = (H:ℝ)^4 := by
        rw [h.Jy, show (X:ℝ)*H*H*(H*q) = (q*X)*H^3 by ring, h.qx]
        ring
      rw [he, hde]
      field_simp

#print axioms grid_cost
#print axioms hyper_cost
#print axioms total_cost

end CellScale
end PrimeReduction.Lattice
end

import PaddedWindow
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Reciprocal slabs and the cyclic hyperbola

The interval (d/(m+1),d/m] contains exactly the positive integers u
with d/u=m. This lets us transfer the estimate for cyclic correlations
to a sum over the original dyadic block, with no discretization loss yet.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

def slab (d m : ℕ) := Ioc (d/(m+1)) (d/m)

def slabRows (X M A u : ℕ) :=
  (Icc 1 A).filter (fun a => M*u ≤ a*X ∧ a*X < 2*M*u)

/-- Unnormalized integer hyperbola sum on the natural-number window. -/
def slabSum (X H M A B : ℕ) (g : ℕ → ℝ) :=
  ∑ u ∈ Icc 1 (2*H), (u:ℝ)⁻¹ * ∑ a ∈ slabRows X M A u, ∑ b ∈ Icc 1 B,
    plainCorr X H g u (a*b*X/u)

def gridRows (N H : ℕ) [NeZero N] :=
  univ.filter (fun u : ZMod N => 1 ≤ u.val ∧ u.val ≤ 2*H)

variable {N : ℕ} [NeZero N] {X H M A B m a b u d : ℕ}
    {g : ℕ → ℝ} {F L E : ℝ}

theorem mem_gridRows {r : ZMod N} :
    r ∈ gridRows N H ↔ 1 ≤ r.val ∧ r.val ≤ 2*H := by simp [gridRows]

theorem slabRows_size (hX : 0 < X) (M A u : ℕ) :
    ((slabRows X M A u).card:ℝ) ≤ 2*M/(X:ℝ) * u := by
  have hs : slabRows X M A u ⊆ Icc 1 (2*M*u/X) := by
    intro a ha
    obtain ⟨ha',_,hhi⟩ := mem_filter.mp ha
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha').1,(Nat.le_div_iff_mul_le hX).mpr hhi.le⟩
  have hc : (slabRows X M A u).card ≤ 2*M*u/X := by
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hs
  apply (Nat.cast_le.mpr hc).trans
  apply Nat.cast_div_le.trans_eq
  push_cast
  ring

theorem slab_shift_le (hu : 0 < u) (ha : a ∈ slabRows X M A u)
    (hb : b ∈ Icc 1 B) : a*b*X/u ≤ 2*M*B := by
  have hhi := (mem_filter.mp ha).2.2
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  apply le_trans _ (Nat.mul_le_mul_left (2*M) hb₂)
  apply le_of_lt
  rw [Nat.div_lt_iff_lt_mul hu]
  calc
    _ = a*X*b := by ring
    _ < 2*M*u*b := Nat.mul_lt_mul_of_pos_right hhi hb₁
    _ = _ := by ring

omit [NeZero N] in
theorem vShift_int (u : ZMod N) (X a b : ℕ) :
    vShift X a b u = a*b*X/u.val := by
  rw [vShift, ← Nat.cast_mul, ← Nat.cast_mul, Nat.floor_div_eq_div]

theorem Window.slab_eq (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N) (A : ℕ) :
    (slabSum X H M A B g:ℂ) =
      N * hyperbola X (pad N X H g) (gridRows N H)
        (fun u => slabRows X M A u.val) B := by
  rw [slabSum, Complex.ofReal_sum, hyperbola, mul_sum]
  apply sum_bij' (fun (u : ℕ) _ => (u:ZMod N)) (fun r _ => r.val)
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    rw [mem_gridRows, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hlo,hhi⟩
  · exact fun r hr => mem_Icc.mpr (mem_gridRows.mp hr)
  · intro u hu
    exact ZMod.val_natCast_of_lt (by have := mem_Icc.mp hu; omega)
  · exact fun r _ => ZMod.natCast_zmod_val r
  · intro u hu
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hu
    have he : (u:ZMod N).val = u := ZMod.val_natCast_of_lt (by omega)
    simp only [he, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, vShift_int]
    rw [mul_left_comm]
    congr 1
    simp only [mul_sum]
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    have hv := slab_shift_le hlo ha hb
    exact h.corr_pad (by omega)

/-- An explicit ordinary-integer bound in terms of the quadratic-wave input. -/
theorem Window.slab_bound (h : Window X H g F L) (hN : 4*H + 2*M*B + 1 < N)
    {p : Parameters} {U : Finset (ZMod N)}
    (hU : U ⊆ gridRows N H) (had : Admissible p X A B U F L E)
    (hw : ∀ α β : ℝ, |α| ≤ p.num/(2*(X:ℝ)) → |β| ≤ p.chirpFreq/N →
      ‖quadWave X H g α β‖ ≤ N * E) :
    |slabSum X H M A B g| ≤
      N * hyperLoss p (gridRows N H) U A B (2*M/(X:ℝ)) F L E := by
  have hx : 0 < X := by have := h.sep; omega
  have hn : 2*H+1 < N := by omega
  have hwrap : NoWrap (pad N X H g) U := by
    intro u hu t ht
    have := h.pad_support t ht
    have := mem_gridRows.mp (hU hu)
    omega
  have hp := h.central_of_quadWave (by omega : 2*H < N) p hw
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h.slab_eq hN A, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  exact hyperbola_bound (by exact_mod_cast hx) had h.nonneg h.pad_size (h.pad_diff hn)
    (fun t ht => by have := h.pad_support t ht; omega) hwrap hU
    (fun _ hu => (mem_gridRows.mp hu).1) (fun _ _ => filter_subset _ _)
    (by positivity) (fun u _ => slabRows_size hx M A u.val) hp



/-! ## The disjoint union of reciprocal slabs -/

theorem mem_slab (hm : 0 < m) (hu : 0 < u) : u ∈ slab d m ↔ d/u = m := by
  rw [slab, mem_Ioc, Nat.div_lt_iff_lt_mul (Nat.succ_pos m), Nat.le_div_iff_mul_le hm,
    Nat.mul_comm u (m+1), Nat.mul_comm u m, ← Nat.div_lt_iff_lt_mul hu,
    ← Nat.le_div_iff_mul_le hu]
  omega

theorem slab_pos (hu : u ∈ slab d m) : 0 < u :=
  lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hu).1

private lemma valid_row (hu : 0 < u) : M*u ≤ d ∧ d < 2*M*u ↔ d/u ∈ Ico M (2*M) := by
  rw [mem_Ico, Nat.le_div_iff_mul_le hu, Nat.div_lt_iff_lt_mul hu]

theorem sum_slabs (hM : 0 < M) (d R : ℕ) (f : ℕ → ℝ) (hf : ∀ u, R < u → f u = 0) :
    (∑ m ∈ Ico M (2*M), ∑ u ∈ slab d m, f u) =
      ∑ u ∈ Icc 1 R with M*u ≤ d ∧ d < 2*M*u, f u := by
  rw [sum_sigma' (σ := fun _ : ℕ => ℕ)]
  apply sum_bij_ne_zero (fun p _ _ => p.2)
  · rintro ⟨m,u⟩ hp hne
    obtain ⟨hm,hu⟩ := mem_sigma.mp hp
    have hu₀ := slab_pos hu
    have he := (mem_slab (hM.trans_le (mem_Ico.mp hm).1) hu₀).mp hu
    have hub : u ≤ R := le_of_not_gt (fun h => hne (hf _ h))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hu₀,hub⟩,(valid_row hu₀).mpr (by rwa [he])⟩
  · rintro ⟨m,u⟩ hp _ ⟨n,v⟩ hq _ he
    obtain ⟨hm,hu⟩ := mem_sigma.mp hp
    obtain ⟨hn,hv⟩ := mem_sigma.mp hq
    have he₁ := (mem_slab (hM.trans_le (mem_Ico.mp hm).1) (slab_pos hu)).mp hu
    have he₂ := (mem_slab (hM.trans_le (mem_Ico.mp hn).1) (slab_pos hv)).mp hv
    change u = v at he
    subst v
    have hmn : m = n := he₁.symm.trans he₂
    subst n
    rfl
  · intro u hu hne
    obtain ⟨hu',hv⟩ := mem_filter.mp hu
    have hu₀ : 0 < u := (mem_Icc.mp hu').1
    have hm := (valid_row hu₀).mp hv
    refine ⟨⟨d/u,u⟩,mem_sigma.mpr ⟨hm,?_⟩,hne,rfl⟩
    exact (mem_slab (hM.trans_le (mem_Ico.mp hm).1) hu₀).mpr rfl
  · intros; rfl

theorem Window.slab_reindex (h : Window X H g F L) (hM : 1 ≤ M) (A B : ℕ) :
    slabSum X H M A B g =
    ∑ a ∈ Icc 1 A, ∑ b ∈ Icc 1 B, ∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
  rw [slabSum]
  simp only [slabRows, sum_filter, mul_ite, mul_zero, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have he (b : ℕ) : (∑ m ∈ Ico M (2*M), ∑ u ∈ slab (a*X) m,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u)) =
      ∑ u ∈ Icc 1 (2*H) with M*u ≤ a*X ∧ a*X < 2*M*u,
      (u:ℝ)⁻¹ * plainCorr X H g u (a*b*X/u) := by
    exact sum_slabs hM _ _ _ (fun _ hu => by rw [h.corr_large hu, mul_zero])
  simp_rw [he, sum_filter]
  rw [sum_comm (s := Icc 1 B)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_ite_irrel]
  simp

#print axioms Window.slab_eq
#print axioms Window.slab_bound
#print axioms sum_slabs
#print axioms Window.slab_reindex

end PrimeReduction.Lattice
end

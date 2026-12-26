import ShiftAveraging

/-!
# Periodizing a row in a prescribed column residue

Sampling only columns n congruent to j modulo v changes the period
from m to mv. The translate in the residue variable does not affect
the average or the step bound.
-/

open Finset
noncomputable section
namespace Erdos470.Elementary
open PrimeReduction PrimeReduction.Cyclic PrimeReduction.Lattice

variable {X H M A B ℓ m n t a b u v i j : ℕ} {g : ℕ → ℝ} {F L : ℝ}

def restrictedFrozen (X H : ℕ) (g : ℕ → ℝ) (a b v j m t : ℕ) :=
  resSum (Icc 1 (X+H)) v j (fun n => four g (m*n+t*(X/m)) (a*(X/m)) (b*m))

private lemma support_card {s : Finset ℕ} {y : ℕ → ℕ} (hX : H < X) (hM : 1 ≤ M)
    (hB : 2*H/M ≤ B) (hy : ∀ i ∈ s, y i ∈ Icc (X-H) (X+H))
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i < j → y i + M ≤ y j) : s.card ≤ B+1 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hc := separated_count (s := s) (f := fun i => (y i:ℝ)) hM'
    (by exact_mod_cast (by omega : X-H ≤ X+H) : (↑(X-H):ℝ) ≤ ↑(X+H:ℕ))
    (fun i hi => ⟨Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).1,
      Nat.cast_le.mpr (mem_Icc.mp (hy i hi)).2⟩)
    (fun i hi j hj hij => by exact_mod_cast hsep i hi j hj hij)
  rw [Nat.cast_add, Nat.cast_sub hX.le, show (X:ℝ)+H-(X-H) = 2*H by ring] at hc
  have hb := (div_lt_iff₀ hM').mpr (span_lt hM hB)
  have : (s.card:ℝ) < (B:ℝ)+2 := by linarith
  have : s.card < B+2 := by exact_mod_cast this
  omega

private lemma affine_count (hX : H < X) (hM : 1 ≤ M) (hB : 2*H/M ≤ B)
    (hm : M ≤ m) (c : ℕ) {s : Finset ℕ} :
    (s.filter fun n => m*n+c ∈ Icc (X-H) (X+H)).card ≤ B+1 := by
  apply support_card (y := fun n => m*n+c) hX hM hB (fun _ hi => (mem_filter.mp hi).2)
  intro i _ j _ hij
  have h := Nat.mul_le_mul_left m (show i+1 ≤ j by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem restricted_freeze (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |restrictedRow X H g a b v j (m+t) - restrictedFrozen X H g a b v j m t| ≤
      2*((B:ℝ)+1)*variation F L * drift X M A B ℓ := by
  let I := Icc (X-H) (X+H)
  let J := (Icc 1 (X+H)).filter (fun n => n ≡ j [MOD v])
  let S := J.filter fun n => (m+t)*n+0 ∈ I
  let T := J.filter fun n => m*n+t*(X/m) ∈ I
  let w := productWeight X H g
  let z (n : ℕ) := box w (m+t) (m+t+a) n (n+b) -
      four g (m*n+t*(X/m)) (a*(X/m)) (b*m)
  have he : restrictedRow X H g a b v j (m+t) - restrictedFrozen X H g a b v j m t =
      ∑ n ∈ S ∪ T, z n := by
    rw [restrictedRow, restrictedFrozen, resSum, resSum, ← sum_sub_distrib]
    symm
    apply sum_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    intro n hn hout
    have hs : (m+t)*n ∉ I := fun h₁ =>
      hout (mem_union_left _ (mem_filter.mpr ⟨hn,h₁⟩))
    have ht' : m*n+t*(X/m) ∉ I := fun h₁ =>
      hout (mem_union_right _ (mem_filter.mpr ⟨hn,h₁⟩))
    simp only [z,w,box, h.product_eq, four, h.zero_of_out hs, h.zero_of_out ht',
      zero_mul, sub_self]
  have hc : (S ∪ T).card ≤ 2*(B+1) := by
    have hs : S.card ≤ B+1 := affine_count h.sep hM hB (le_trans hm (Nat.le_add_right _ _)) _
    have ht' : T.card ≤ B+1 := affine_count h.sep hM hB hm _
    exact (card_union_le _ _).trans (by omega)
  have hz (n : ℕ) (hn : n ∈ S ∪ T) : |z n| ≤ variation F L * drift X M A B ℓ := by
    apply h.freeze_move hM hm hB ht ha hb
    rcases mem_union.mp hn with hi | hi
    · exact Or.inl (mem_filter.mp hi).2
    · exact Or.inr (mem_filter.mp hi).2
  rw [he, mul_assoc _ (variation F L)]
  apply (abs_sum_card hz).trans
  have := h.var_nonneg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold drift; positivity)

private lemma restricted_affine (h : Window X H g F L) (hm : 0 < m)
    {c : ℕ} (hc : c < X-H) (r s : ℕ) :
    resSum (Icc 1 (X+H)) v j (fun n => four g (m*n+c) r s) =
      residue X H g r s ((m*j+c:ℕ):ZMod (m*v)) := by
  rw [resSum,residue]
  apply sum_bij_ne_zero (fun n _ _ => m*n+c)
  · intro n hn hne
    have hg : g (m*n+c) ≠ 0 := fun hzero => hne (by simp [four,hzero])
    exact mem_filter.mpr ⟨h.support _ hg,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (((mem_filter.mp hn).2.mul_left' m).add_right c)⟩
  · intro i _ _ j _ _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  · intro x hx hne
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx'
    have hxj := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have hd : m ∣ x-c := by
      have h₁ : m*j+c ≡ c [MOD m] := by
        rw [Nat.add_comm]
        exact Nat.add_mul_mod_self_left _ _ _
      exact (Nat.modEq_iff_dvd' (by omega : c ≤ x)).mp ((hxj.of_mul_right v).trans h₁).symm
    have he' : m*((x-c)/m)+c = x := by rw [Nat.mul_div_cancel' hd]; omega
    have hj : (x-c)/m ≤ X+H := (Nat.div_le_self _ _).trans (by omega)
    have hj' : 1 ≤ (x-c)/m :=
      Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-c) hd) hm
    have hr : (x-c)/m ≡ j [MOD v] := by
      apply Nat.ModEq.mul_left_cancel' hm.ne'
      apply Nat.ModEq.add_right_cancel' c
      rwa [he']
    exact ⟨(x-c)/m,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj',hj⟩,hr⟩,by rwa [he'],he'⟩
  · intros; rfl

def resPeriodic (X H : ℕ) (g : ℕ → ℝ) (a b m v i j : ℕ) (r : ZMod (m*v)) : ℂ :=
  (residue X H g (a*(X/m)) (b*m) (r + ((m*j + i*(X/m):ℕ):ZMod (m*v))) : ℂ)

theorem resPeriodic_row (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hw : 2*ℓ ≤ M) (ht : i+u*t < ℓ) (a b v j : ℕ) :
    (restrictedFrozen X H g a b v j m (i+u*t) : ℂ) =
      resPeriodic X H g a b m v i j ((t:ZMod (m*v)) * ((u*(X/m):ℕ):ZMod (m*v))) := by
  rw [restrictedFrozen,restricted_affine h (hM.trans hm) (start_below hX h.sep hm hw ht),
    resPeriodic]
  rw [← Nat.cast_mul,← Nat.cast_add,show t*(u*(X/m))+(m*j+i*(X/m)) =
    m*j+(i+u*t)*(X/m) by ring]

theorem resPeriodic_mean [NeZero (m*v)] (X H : ℕ) (g : ℕ → ℝ) (a b i j : ℕ) :
    hat (resPeriodic X H g a b m v i j) 0 =
      (((v:ℝ)⁻¹ * cellMean X H g a b m:ℝ):ℂ) := by
  rw [hat,ZMod.dft_apply_zero,cellMean,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_natCast,← residue_total (m := m*v),
    Complex.ofReal_sum]
  unfold resPeriodic
  rw [Nat.cast_mul,mul_inv_rev,mul_assoc]
  congr 2
  exact Fintype.sum_equiv (Equiv.addRight ((m*j+i*(X/m):ℕ):ZMod (m*v))) _ _ (fun _ => rfl)

theorem resPeriodic_diff (h : Window X H g F L) (hM : 1 ≤ M)
    (hm : M ≤ m) (hv : 1 ≤ v) (hB : 2*H/M ≤ B) (a b i j : ℕ) (r : ZMod (m*v)) :
    ‖diff (resPeriodic X H g a b m v i j) r‖ ≤ 2*((B:ℝ)+1) * variation F L := by
  rw [diff,resPeriodic,resPeriodic,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    add_right_comm r 1]
  exact h.residue_step hM (hm.trans (Nat.le_mul_of_pos_right _ hv)) hB _ _ _

#print axioms restricted_freeze
#print axioms resPeriodic_row
#print axioms resPeriodic_mean
#print axioms resPeriodic_diff

end Erdos470.Elementary
end

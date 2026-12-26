import CellGeometry

/-!
# The periodic function on a lattice cell

The arithmetic progression in the residue variable has an integer step.
Its average will be estimated by a finite Fourier polynomial.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice
open Cyclic

variable {X H M A B ℓ m n t a b u v : ℕ} {g : ℕ → ℝ} {F L : ℝ}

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
    (hm : M ≤ m) (c : ℕ) :
    ((Icc 1 (X+H)).filter fun n => m*n+c ∈ Icc (X-H) (X+H)).card ≤ B+1 := by
  apply support_card (y := fun n => m*n+c) hX hM hB (fun _ hi => (mem_filter.mp hi).2)
  intro i _ j _ hij
  have h := Nat.mul_le_mul_left m (show i+1 ≤ j by omega)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem Window.freeze_error (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |actualRow X H g a b (m+t) - frozenRow X H g a b m t| ≤
      2*((B:ℝ)+1)*variation F L * drift X M A B ℓ := by
  let I := Icc (X-H) (X+H)
  let J := Icc 1 (X+H)
  let S := J.filter fun n => (m+t)*n+0 ∈ I
  let T := J.filter fun n => m*n+t*(X/m) ∈ I
  let w := productWeight X H g
  let z (n : ℕ) := box w (m+t) (m+t+a) n (n+b) -
      four g (m*n+t*(X/m)) (a*(X/m)) (b*m)
  have he : actualRow X H g a b (m+t) - frozenRow X H g a b m t =
      ∑ n ∈ S ∪ T, z n := by
    rw [actualRow, frozenRow, ← sum_sub_distrib]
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

/-- Periodization by summing each residue class. -/
def residue (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) {m : ℕ} (r : ZMod m) :=
  ∑ x ∈ Icc (X-H) (X+H) with ((x:ℕ):ZMod m) = r, four g x u v

theorem residue_total [NeZero m] (X H : ℕ) (g : ℕ → ℝ) (u v : ℕ) :
    ∑ r : ZMod m, residue X H g u v r = plainCorr X H g u v := by
  simp only [residue, sum_filter]
  rw [sum_comm]
  simp [plainCorr]



private lemma residue_gap {i j : ℕ} (r : ZMod m)
    (hi : (i:ZMod m) = r) (hj : (j:ZMod m) = r) (hij : i < j) : i + m ≤ j := by
  have hd : m ∣ j-i := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hij.le, hi, hj, sub_self]
  have := Nat.le_of_dvd (by omega : 0 < j-i) hd
  omega

theorem Window.residue_step (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (u v : ℕ) (r : ZMod m) :
    |residue X H g u v (r+1) - residue X H g u v r| ≤
      2*((B:ℝ)+1) * variation F L := by
  let S := (Icc (X-H) (X+H)).filter fun x : ℕ => (x:ZMod m) = r
  let T := (Icc (X-H-1) (X+H-1)).filter fun x : ℕ => (x:ZMod m) = r
  have hX := h.sep
  have hs : S.card ≤ B+1 := by
    apply support_card (y := id) hX hM hB (fun _ hx => (mem_filter.mp hx).1)
    intro i hi j hj hij
    have h₀ := residue_gap r (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
    simp only [id]
    omega
  have ht : T.card ≤ B+1 := by
    apply support_card (y := fun x => x+1) hX hM hB
    · intro i hi
      have := mem_Icc.mp (mem_filter.mp hi).1
      rw [mem_Icc]
      omega
    · intro i hi j hj hij
      have h₀ := residue_gap r (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
      omega
  have he₀ : residue X H g u v r = ∑ x ∈ S ∪ T, four g x u v := by
    apply sum_subset subset_union_left
    intro x hx hxs
    have hr := (mem_filter.mp ((mem_union.mp hx).resolve_left hxs)).2
    have hz := h.zero_of_out (x := x) (fun hmem => hxs (mem_filter.mpr ⟨hmem,hr⟩))
    simp [four,hz]
  have he₁ : residue X H g u v (r+1) = ∑ x ∈ S ∪ T, four g (x+1) u v := by
    calc
      _ = ∑ x ∈ T, four g (x+1) u v := by
        rw [residue]
        symm
        refine sum_bij' (fun x _ => x+1) (fun x _ => x-1) ?_ ?_ ?_ ?_ ?_
        · intro i hi
          obtain ⟨hi',hr⟩ := mem_filter.mp hi
          have := mem_Icc.mp hi'
          exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), by rw [Nat.cast_add, Nat.cast_one, hr]⟩
        · intro i hi
          obtain ⟨hi',hr⟩ := mem_filter.mp hi
          have := mem_Icc.mp hi'
          refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
          rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one, hr, add_sub_cancel_right]
        · intro i _; omega
        · intro i hi
          have := mem_Icc.mp (mem_filter.mp hi).1
          omega
        · intros; rfl
      _ = _ := by
        apply sum_subset subset_union_right
        intro x hx hxt
        have hr := (mem_filter.mp ((mem_union.mp hx).resolve_right hxt)).2
        have hz : g (x+1) = 0 := by
          apply h.zero_of_out
          intro hmem
          rw [mem_Icc] at hmem
          exact hxt (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hr⟩)
        simp [four,hz]
  rw [he₀,he₁, ← sum_sub_distrib]
  apply (abs_sum_card (fun x _ => h.four_step x u v)).trans
  have hc : (S ∪ T).card ≤ 2*(B+1) := (card_union_le _ _).trans (by omega)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.var_nonneg



private lemma Window.residue_affine (h : Window X H g F L) (hm : 0 < m)
    {c : ℕ} (hc : c < X-H) (u v : ℕ) :
    (∑ n ∈ Icc 1 (X+H), four g (m*n+c) u v) = residue X H g u v (c:ZMod m) := by
  rw [residue]
  apply sum_bij_ne_zero (fun n _ _ => m*n+c)
  · intro n _ hne
    have hg : g (m*n+c) ≠ 0 := fun hzero => hne (by simp [four,hzero])
    exact mem_filter.mpr ⟨h.support _ hg,by simp⟩
  · intro i _ _ j _ _ he
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel he)
  · intro x hx hne
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hx'
    have hd : m ∣ x-c := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : c ≤ x), he, sub_self]
    have he' : m*((x-c)/m)+c = x := by rw [Nat.mul_div_cancel' hd]; omega
    have hj : (x-c)/m ≤ X+H := (Nat.div_le_self _ _).trans (by omega)
    have hj' : 1 ≤ (x-c)/m :=
      Nat.div_pos (Nat.le_of_dvd (by omega : 0 < x-c) hd) hm
    exact ⟨(x-c)/m,mem_Icc.mpr ⟨hj',hj⟩,by rwa [he'],he'⟩
  · intros; rfl

def periodic (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) (r : ZMod m) : ℂ :=
  (residue X H g (a*(X/m)) (b*m) r : ℂ)

theorem Window.periodic_row (h : Window X H g F L) (hX : 2*H ≤ X)
    (hM : 1 ≤ M) (hm : M ≤ m) (hw : 2*ℓ ≤ M) (ht : t < ℓ) (a b : ℕ) :
    (frozenRow X H g a b m t : ℂ) =
    periodic X H g a b m ((t:ZMod m) * ((X/m:ℕ):ZMod m)) := by
  rw [frozenRow, h.residue_affine (hM.trans hm) (start_below hX h.sep hm hw ht), periodic,
    Nat.cast_mul]

theorem periodic_mean [NeZero m] (X H : ℕ) (g : ℕ → ℝ) (a b : ℕ) :
    hat (periodic X H g a b m) 0 = (cellMean X H g a b m : ℂ) := by
  rw [hat, ZMod.dft_apply_zero, cellMean, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, ← residue_total (m := m), Complex.ofReal_sum]
  rfl

theorem Window.periodic_diff (h : Window X H g F L)
    (hM : 1 ≤ M) (hm : M ≤ m) (hB : 2*H/M ≤ B)
    (a b : ℕ) (r : ZMod m) :
    ‖diff (periodic X H g a b m) r‖ ≤ 2*((B:ℝ)+1) * variation F L := by
  rw [diff, periodic, periodic, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.residue_step hM hm hB _ _ _

#print axioms Window.freeze_error
#print axioms Window.periodic_row
#print axioms periodic_mean
#print axioms Window.periodic_diff

end PrimeReduction.Lattice
end

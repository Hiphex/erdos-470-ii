module

public import Weird470.RoughMass
public import Weird470.DirichletLog

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace DLog

variable {z n k N : ℕ} {L : ℝ}

def choices (z N : ℕ) := (sift z N).filter (fun i => 1 < i)

@[simp] lemma mem_choices : n ∈ choices z N ↔ 1 < n ∧ n ≤ N ∧ Rough z n := by
  rw [choices,mem_filter,mem_sift]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

lemma choice_large (h : n ∈ choices z N) : z < n := by
  have ht : term z n ≠ 0 := by
    obtain ⟨hn,_,hr⟩ := mem_choices.mp h
    rw [term_apply,ite_eq_left hn]
    simp [rho,hr]
  exact lt_of_not_ge (fun h' => ht (term_small (by omega)))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℕ}

def tapes (z N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Fintype.piFinset fun _ : ι => choices z N

lemma mem_tapes : v ∈ tapes z N ι ↔ ∀ i, v i ∈ choices z N := Fintype.mem_piFinset

lemma tape_pos (h : v ∈ tapes z N ι) : 0 < ∏ i, v i :=
  prod_pos fun i _ => zero_lt_one.trans (mem_choices.mp (mem_tapes.mp h i)).1

lemma tape_rough (h : v ∈ tapes z N ι) : Rough z (∏ i, v i) :=
  rough_prod fun i _ => (mem_choices.mp (mem_tapes.mp h i)).2.2

lemma tape_subset (h : v ∈ tapes z N ι) (he : ∏ i, v i = n) (i : ι) :
    v i ∈ n.divisors := by
  subst n
  exact Nat.mem_divisors.mpr ⟨dvd_prod_of_mem v (mem_univ i),(tape_pos h).ne'⟩

def fiber (S : Finset (ι → ℕ)) (n : ℕ) := S.filter (fun v => ∏ i, v i = n)

lemma fiber_bound {S : Finset (ι → ℕ)} (hs : S ⊆ tapes z N ι) (n : ℕ) :
    (fiber S n).card ≤ n.divisors.card ^ Fintype.card ι := by
  let F := Fintype.piFinset (fun _ : ι => n.divisors)
  have hF : F.card = n.divisors.card ^ Fintype.card ι := by simp [F,Fintype.card_piFinset]
  rw [← hF]
  apply card_le_card
  intro v hv
  obtain ⟨h,he⟩ := mem_filter.mp hv
  exact Fintype.mem_piFinset.mpr (tape_subset (hs h) he)

omit [Fintype ι] in
lemma recip_prod (L : ℝ) (s : Finset ι) (v : ι → ℕ) :
    recip L (∏ i ∈ s, v i) = ∏ i ∈ s, recip L (v i) := by
  induction s using Finset.induction_on with
  | empty => simp [recip,tilt]
  | @insert a s ha ih => rw [prod_insert ha,prod_insert ha,recip_mul,ih]

lemma tape_tilt (hz : 1 ≤ log ((z:ℝ)+1)) (N : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ v ∈ tapes z N ι, recip (log ((z:ℝ)+1)) (∏ i, v i)) ≤ (2*exp 1)^Fintype.card ι := by
  unfold tapes
  simp_rw [recip_prod]
  rw [← prod_univ_sum (fun _ : ι => choices z N)
    (fun _ : ι => recip (log ((z:ℝ)+1))),prod_const,card_univ]
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => recip_nonneg _ _) _ _
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
    recip_nonneg _ _)).trans (rough_mass hz N)

lemma tape_mass (hz : 1 ≤ log ((z:ℝ)+1)) {S : Finset (ι → ℕ)}
    (hs : S ⊆ tapes z N ι) {b : ℝ} (hb : ∀ v ∈ S, log ((∏ i, v i:ℕ):ℝ) ≤ b * log ((z:ℝ)+1)) :
    (∑ v ∈ S, 1/((∏ i, v i:ℕ):ℝ)) ≤ exp b * (2*exp 1)^Fintype.card ι := by
  have hL : 0 < log ((z:ℝ)+1) := zero_lt_one.trans_le hz
  have h₁ := (sum_le_sum_of_subset_of_nonneg hs (fun v _ _ =>
    recip_nonneg (log ((z:ℝ)+1)) (∏ i, v i))).trans (tape_tilt hz N ι)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro v hv
  rw [recip,← mul_div_assoc,tilt,← Real.exp_add]
  refine div_le_div_of_nonneg_right (one_le_exp ?_) (by positivity)
  rw [neg_div]
  rw [← sub_eq_add_neg]
  exact sub_nonneg.mpr ((div_le_iff₀ hL).mpr (hb v hv))

def splitFirst (v : Fin (k+1) → ℕ) : ℕ × ℕ := (v 0,∏ i : Fin k, v i.succ)

lemma split_mem {v : Fin (k+1) → ℕ} (h : v ∈ fiber (tapes z N (Fin (k+1))) n) :
    splitFirst v ∈ n.divisorsAntidiagonal := by
  obtain ⟨hv,he⟩ := mem_filter.mp h
  exact Nat.mem_divisorsAntidiagonal.mpr
    ⟨(Fin.prod_univ_succ v).symm.trans he,he ▸ (tape_pos hv).ne'⟩

lemma term_coeff (z : ℕ) (hn : n ≤ N) :
    term z n = if n ∈ choices z N then 1 else 0 := by
  classical
  by_cases h : 1 < n <;> simp [h,rho,hn]

lemma split_fibers {t : ℕ × ℕ} (hN : n ≤ N) (ht : t ∈ n.divisorsAntidiagonal) (k : ℕ) :
    (∑ v ∈ fiber (tapes z N (Fin (k+1))) n with splitFirst v = t, (1:ℝ)) =
      term z t.1 * ((fiber (tapes z N (Fin k)) t.2).card:ℝ) := by
  obtain ⟨a,b⟩ := t
  have h := Nat.mem_divisorsAntidiagonal.mp ht
  change a*b = n ∧ n ≠ 0 at h
  have ha : a ≤ N := (Nat.le_of_dvd (by omega : 0 < n)
    (show a ∣ n from ⟨b,h.1.symm⟩)).trans hN
  change _ = term z a * ((fiber (tapes z N (Fin k)) b).card:ℝ)
  rw [term_coeff z ha]
  split
  · rename_i hc
    rw [one_mul]
    have he : ((fiber (tapes z N (Fin k)) b).card:ℝ) =
        ∑ _ ∈ fiber (tapes z N (Fin k)) b, (1:ℝ) := by simp
    rw [he]
    refine sum_bij' (fun v _ => fun i => v i.succ)
      (fun v _ => Fin.cons (α:=fun _ => ℕ) a v) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro v hv
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_tapes.mpr (fun i =>
        mem_tapes.mp (mem_filter.mp h₁).1 i.succ), congrArg Prod.snd h₂⟩
    · intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      have hu : Fin.cons (α:=fun _ => ℕ) a v ∈ tapes z N (Fin (k+1)) := by
        apply mem_tapes.mpr
        intro i
        cases i using Fin.cases with
        | zero => exact hc
        | succ i => simpa using mem_tapes.mp hv' i
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,?_⟩,?_⟩
      · rw [Fin.prod_univ_succ]
        simpa [he] using h.1
      · simp [splitFirst,he]
    · intro v hv
      have he : v 0 = a := congrArg Prod.fst (mem_filter.mp hv).2
      rw [← he]
      exact Fin.cons_self_tail v
    · intro v _
      ext i
      simp
  · rename_i hc
    rw [zero_mul]
    apply sum_eq_zero
    intro v hv
    have h₁ := mem_tapes.mp (mem_filter.mp (mem_filter.mp hv).1).1 0
    have he : v 0 = a := congrArg Prod.fst (mem_filter.mp hv).2
    exact (hc (he ▸ h₁)).elim

theorem formula_card (z k : ℕ) (hn : n ≤ N) :
    (term z ^ k) n = ((fiber (tapes z N (Fin k)) n).card:ℝ) := by
  induction k generalizing n with
  | zero =>
    have h : tapes z N (Fin 0) = {(fun _ => 1)} := by
      ext v
      simp [mem_tapes,Subsingleton.elim v (fun _ => 1)]
    by_cases he : n = 1 <;> simp [fiber,h,he,Ne.symm]
  | succ k ih =>
    have he := sum_fiberwise_of_maps_to (s:=fiber (tapes z N (Fin (k+1))) n)
      (g:=splitFirst) (t:=n.divisorsAntidiagonal) (fun _ h => split_mem h)
      (fun _ => (1:ℝ))
    rw [sum_const,nsmul_eq_mul,mul_one] at he
    rw [pow_succ',ArithmeticFunction.mul_apply,← he]
    refine sum_congr rfl ?_
    intro t ht
    have h := Nat.mem_divisorsAntidiagonal.mp ht
    have hd : t.2 ∣ n := h.1 ▸ dvd_mul_left _ _
    rw [split_fibers hn ht k,ih ((Nat.le_of_dvd (by omega) hd).trans hn)]


end DLog
end Erdos470.Elementary
end

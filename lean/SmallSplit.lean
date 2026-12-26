import SmoothTarget

/-!
# First crossings in an ordered factorization

First separate the first coordinate larger than U. On the remaining
tapes mark the first prefix whose product exceeds U. The marking
condition depends only on that prefix, so a large complementary product
gives a Cartesian product of two sets of tapes. If the complementary
product is small, the last coordinate of the prefix lies in a narrow band.
-/

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma split_large_real (h : U ≤ N) (z k : ℕ) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z N (Fin (k+1)), g (∏ j, v j)) =
      (∑ v ∈ tapes z U (Fin (k+1)), g (∏ j, v j)) +
      ∑ i : Fin (k+1), ∑ u ∈ before z N U i,
        ∑ r ∈ choices z N with U < r, g ((∏ j, u j)*r) := by
  apply Complex.ofReal_inj.mp
  simpa only [multilinear,Complex.ofReal_sum,Complex.ofReal_add,
    mark_reindex z U N (F:=fun n => (g n:ℂ))] using
    split_large h z k (fun n => (g n:ℂ))

def lead (v : Fin (k+1) → ℕ) (i : Fin (k+1)) := ∏ j ∈ Iic i, v j
def trail (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :=
  ∏ j : {j // ¬ j ≤ i}, v j

lemma lead_eq (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    lead v i = ∏ j : {j // j ≤ i}, v j :=
  prod_subtype _ (fun _ => mem_Iic) v

lemma lead_mul_trail (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    lead v i * trail v i = ∏ j, v j := by
  rw [lead_eq]
  exact Fintype.prod_subtype_mul_prod_subtype (· ≤ i) v

lemma split_cross (z k : ℕ) (h : ∀ n ≤ U, g n = 0) :
    (∑ v ∈ tapes z U (Fin (k+1)), g (∏ j, v j)) =
      ∑ i : Fin (k+1),
        ((∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
            g (∏ j, v j)) +
         (∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ trail v i ≤ U,
            g (∏ j, v j))) := by
  simp only [sum_filter, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro v _
  let c := g (∏ j, v j)
  have hz : (if ∀ i, lead v i ≤ U then (c:ℂ) else 0) = 0 := by
    split
    · rename_i he
      have hu := he (Fin.last k)
      have ht : Iic (Fin.last k) = univ := by ext; simp [Fin.le_last]
      rw [lead,ht] at hu
      simp [c,h _ hu]
    · rfl
  have he := mark_one U (lead v) (c:ℂ)
  rw [hz,zero_add] at he
  apply Complex.ofReal_inj.mp
  rw [← show (∑ i, if firstLarge U (lead v) i then (c:ℂ) else 0) =
      (g (∏ j, v j):ℂ) from he,Complex.ofReal_sum]
  refine sum_congr rfl ?_
  intro i _
  change _ = (((if _ then c else 0) + (if _ then c else 0) : ℝ):ℂ)
  by_cases hm : firstLarge U (lead v) i
  · rcases lt_or_ge U (trail v i) with ht|ht
    · simp [hm,ht,ht.not_ge]
    · simp [hm,ht,ht.not_gt]
  · simp [hm]

def front (i : Fin (k+1)) (x : {j // j ≤ i} → ℕ) (j : Fin (k+1)) :=
  if h : j ≤ i then x ⟨j,h⟩ else 1

def leftTapes (z U : ℕ) (i : Fin (k+1)) :=
  (tapes z U {j // j ≤ i}).filter fun x => firstLarge U (lead (front i x)) i

def rightTapes (z U : ℕ) (i : Fin (k+1)) :=
  (tapes z U {j // ¬ j ≤ i}).filter fun x => U < ∏ j, x j

lemma front_lead (i : Fin (k+1)) (x : {j // j ≤ i} → ℕ) :
    lead (front i x) i = ∏ j, x j := by
  rw [lead_eq]
  exact prod_congr rfl (fun j _ => dif_pos j.property)

lemma front_mark (v : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    firstLarge U (lead (front i (fun j => v j))) i ↔ firstLarge U (lead v) i := by
  have h (j) (hj : j ≤ i) : lead (front i (fun j => v j)) j = lead v j := by
    exact prod_congr rfl (fun l hl => dif_pos ((mem_Iic.mp hl).trans hj))
  unfold firstLarge
  rw [h _ le_rfl]
  exact and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj.le]

lemma cross_reindex (z U : ℕ) (i : Fin (k+1)) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ U < trail v i,
        g (∏ j, v j)) =
      ∑ x ∈ leftTapes z U i, ∑ y ∈ rightTapes z U i, g ((∏ j, x j)*(∏ j, y j)) := by
  rw [← sum_product']
  refine sum_equiv (Equiv.piEquivPiSubtypeProd (· ≤ i) (fun _ => ℕ)) ?_ ?_
  · intro v
    change _ ↔ ((fun j : {j // j ≤ i} => v j),(fun j : {j // ¬ j ≤ i} => v j)) ∈ _
    simp only [mem_filter,mem_product,leftTapes,rightTapes,front_mark,mem_tapes]
    constructor
    · rintro ⟨ht,hf,hh⟩
      exact ⟨⟨fun j => ht j,hf⟩,fun j => ht j,hh⟩
    · rintro ⟨⟨ht,hf⟩,ht',hh⟩
      refine ⟨?_,hf,hh⟩
      intro j
      exact if hj : j ≤ i then ht ⟨j,hj⟩ else ht' ⟨j,hj⟩
  · intro v _
    exact congrArg g (Fintype.prod_subtype_mul_prod_subtype (· ≤ i) v).symm


lemma prev_small {v : Fin (k+1) → ℕ} {i : Fin (k+1)} (hu : 1 ≤ U)
    (hm : firstLarge U (lead v) i) : (∏ j ∈ Iio i, v j) ≤ U := by
  by_cases h : (Iio i).Nonempty
  · let l := (Iio i).max' h
    have hl : l < i := mem_Iio.mp (max'_mem _ _)
    have he : Iio i = Iic l := by
      ext j
      exact ⟨fun hj => mem_Iic.mpr (le_max' _ _ hj),
        fun hj => mem_Iio.mpr ((mem_Iic.mp hj).trans_lt hl)⟩
    rw [he]
    exact hm.2 _ hl
  · rwa [not_nonempty_iff_eq_empty.mp h,prod_empty]

lemma narrow_coordinate {v : Fin (k+1) → ℕ} {i : Fin (k+1)} (hu : 1 ≤ U)
    (hm : firstLarge U (lead v) i) (ht : trail v i ≤ U)
    (hp : A*U*U < ∏ j, v j) : A < v i := by
  by_contra! hc
  have he : Iic i = insert i (Iio i) := by
    ext j
    simp only [mem_Iic,mem_insert,mem_Iio]
    exact le_iff_eq_or_lt
  have hne : i ∉ Iio i := by simp
  rw [← lead_mul_trail v i,lead,he,prod_insert hne] at hp
  exact hp.not_ge (Nat.mul_le_mul (Nat.mul_le_mul hc (prev_small hu hm)) ht)

lemma narrow_reindex (z U A : ℕ) (i : Fin (k+1)) (g : ℕ → ℝ) :
    (∑ v ∈ tapes z U (Fin (k+1)) with A < v i, |g (∏ j, v j)|) =
      ∑ r ∈ choices z U with A < r, ∑ u ∈ tapes z U (Fin k), |g (r*(∏ j, u j))| := by
  rw [← sum_product']
  refine sum_bij' (fun v _ => (v i,fun j => v (i.succAbove j)))
    (fun p _ => i.insertNth (α:=fun _ => ℕ) p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨ht,hf⟩ := mem_filter.mp hv
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_tapes.mp ht i,hf⟩,
      mem_tapes.mpr (fun j => mem_tapes.mp ht (i.succAbove j))⟩
  · rintro ⟨r,u⟩ hh
    obtain ⟨hr,hu⟩ := mem_product.mp hh
    obtain ⟨ht,hf⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_tapes.mpr ?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa using ht
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
      simpa using mem_tapes.mp hu l
    · simpa using hf
  · exact fun v _ => i.insertNth_self_removeNth v
  · rintro ⟨r,u⟩ _
    simp
  · intro v _
    rw [Fin.prod_univ_succAbove v i]

theorem narrow_cross (z : ℕ) (i : Fin (k+1)) (hu : 1 ≤ U)
    (hp : ∀ n, g n ≠ 0 → A*U*U < n) :
    |∑ v ∈ tapes z U (Fin (k+1)) with firstLarge U (lead v) i ∧ trail v i ≤ U,
        g (∏ j, v j)| ≤
      ∑ r ∈ choices z U with A < r, ∑ u ∈ tapes z U (Fin k), |g (r*(∏ j, u j))| := by
  rw [← narrow_reindex z U A i g]
  apply (abs_sum_le_sum_abs _ _).trans
  let S := (tapes z U (Fin (k+1))).filter fun v =>
    firstLarge U (lead v) i ∧ trail v i ≤ U
  have hx : (S.filter fun v => A < v i) ⊆
      (tapes z U (Fin (k+1))).filter fun v => A < v i := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => abs_nonneg _))
  refine le_of_eq (sum_subset (filter_subset _ S) ?_).symm
  intro v hv hv'
  rw [abs_eq_zero]
  by_contra hg
  obtain ⟨hm,ht⟩ := (mem_filter.mp hv).2
  exact hv' (mem_filter.mpr ⟨hv,narrow_coordinate hu hm ht (hp _ hg)⟩)

#print axioms split_cross
#print axioms cross_reindex
#print axioms narrow_cross

end Small
end Erdos470.Elementary.Transfer
end

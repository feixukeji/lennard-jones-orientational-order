import Orient.Rec.Period

/-! Quadratic counting on the period. Only the points in one chosen lift of
the ball are counted, even when the radius exceeds the injectivity radius. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec

variable {α : Type} {p : Period} {η : ℝ}

def Apart (p : Period) (η : ℝ) (s : Finset α) (f : α → Plane) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → η < sepDist p (f i) (f j)

lemma Apart.mono {s t : Finset α} {f : α → Plane} (h : Apart p η s f) (e : t ⊆ s) :
    Apart p η t f := fun i hi j hj => h i (e hi) j (e hj)

lemma plane_count {s : Finset α} {f : α → Plane} {d : ℝ}
    (hη : 0 < η) (hd : 0 ≤ d) (hs : Sep η f s) (h : ∀ i ∈ s, ‖f i‖ ≤ d) :
    (s.card : ℝ) ≤ (4*d/η + 5)^2 := by
  let t := η/2
  have ht : 0 < t := by unfold t; positivity
  let n := ⌈d/t⌉₊
  let I := Finset.Icc (-(n:ℤ)-1) (n:ℤ)
  have bound {x : ℝ} (hx : |x| ≤ d) : ⌊x/t⌋ ∈ I := by
    have hi := (div_le_div_of_nonneg_right (abs_le.mp hx).2 ht.le).trans (Nat.le_ceil (d/t))
    have lo := div_le_div_of_nonneg_right (abs_le.mp hx).1 ht.le
    rw [neg_div] at lo
    have a : -(n:ℝ)-1 ≤ ⌊x/t⌋ := by
      unfold n
      linarith [Int.lt_floor_add_one (x/t),Nat.le_ceil (d/t)]
    have b := (Int.floor_le (x/t)).trans hi
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast a,by exact_mod_cast b⟩
  have c : s.card ≤ (I ×ˢ I).card := by
    refine Finset.card_le_card_of_injOn (fun i => cellIdx t (f i)) ?_ ?_
    · intro i hi
      have e := norm_sq_coord (f i)
      apply Finset.mem_product.mpr
      constructor
      · apply bound
        exact (le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (f i 1)])
          (norm_nonneg _)).trans (h i hi)
      · apply bound
        exact (le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg (f i 0)])
          (norm_nonneg _)).trans (h i hi)
    intro i hi j hj eq
    by_contra ne
    have e := norm_sq_lt_of_cellIdx_eq ht eq
    unfold t at e
    nlinarith [hs i hi j hj ne]
  have ci : I.card = 2*n+2 := by rw [Int.card_Icc]; omega
  rw [Finset.card_product,ci,← pow_two] at c
  refine (Nat.cast_le.mpr c).trans ?_
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have e : (n:ℝ) < d/t+1 := Nat.ceil_lt_add_one (by positivity)
  rw [show d/t = 2*d/η by unfold t; ring] at e
  linarith [show 4*d/η = 2*(2*d/η) by ring]

lemma period_count {s : Finset α} {f : α → Plane} {d : ℝ} {z : Plane}
    (hη : 0 < η) (hd : 0 ≤ d) (hs : Apart p η s f)
    (h : ∀ i ∈ s, sepDist p (f i) z < d) :
    (s.card : ℝ) ≤ (4*d/η + 5)^2 := by
  choose! v hv using fun i hi => p.sep_approx (h i hi)
  refine plane_count (f := fun i => f i-z+p.shift (v i)) hη hd ?_ fun i hi => (hv i hi).le
  intro i hi j hj ne
  have e := (hs i hi j hj ne).le.trans (p.sep_le _ _ (v i-v j))
  rw [p.shift_sub] at e
  dsimp only
  rw [show f i-z+p.shift (v i)-(f j-z+p.shift (v j)) =
    f i-f j+(p.shift (v i)-p.shift (v j)) by abel]
  exact e

lemma count_near {s : Finset α} {f : α → Plane} {K : Finset Plane} {d : ℝ}
    (hη : 0 < η) (hd : 0 ≤ d) (hs : Apart p η s f)
    (h : ∀ i ∈ s, ∃ z ∈ K, sepDist p (f i) z < d) :
    (s.card : ℝ) ≤ K.card * (4*d/η + 5)^2 := by
  let U := fun z => s.filter (fun i => sepDist p (f i) z < d)
  have e : s ⊆ K.biUnion U := by
    intro i hi
    obtain ⟨z,hz,t⟩ := h i hi
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hi,t⟩⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card e).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => period_count hη hd (hs.mono (Finset.filter_subset _ _))
    (fun _ hi => (Finset.mem_filter.mp hi).2)

lemma apart_image {X : Cloud} (h : separated p η X) :
    Apart p η (X.image Prod.fst) id := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact h a ha b hb (fun e => ne (congrArg Prod.fst e))

lemma fst_inj {X : Cloud} (hη : 0 < η) (h : separated p η X) :
    InjOn Prod.fst (X : Set (Plane × Bits)) := by
  intro a ha b hb e
  by_contra ne
  have u := h a ha b hb ne
  rw [e,p.sep_self] at u
  exact hη.not_ge u.le

end Orient.Rec

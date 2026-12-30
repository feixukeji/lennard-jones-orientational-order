import Orient.Swap.Str.Gap
import Orient.Swap.Polygon

/-! A good zero-bit centre with good neighbours has precisely six nonzero
terms in (3.2). This deals with the sum over tuples in the actual trigger. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {l q t : ℝ} {S : Set Plane} {x : Plane} {v : Fin 6 → Plane}

def Fan (l q : ℝ) (x : Plane) (v : Fin 6 → Plane) :=
  ∀ i, err l (v i-x) ≤ q ∧ err l (v (i+1)-v i) ≤ q ∧
    0 < Local.cross (v i-x) (v (i+1)-x)

lemma fan_next (hl : 0 < l) (f : Fan l (1/100) x v) (i : Fin 6) :
    dist (v (i+1)-x) (rot6 (v i-x)) ≤ 0.012*l := by
  have h := hex_step hl (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num)
    (err_sq hl (f i).1) (err_sq hl (f (i+1)).1)
    (by rw [sub_sub_sub_cancel_right]; exact err_sq hl (f i).2.1) (f i).2.2
  rw [dist_eq_norm]
  linarith

private lemma fall_ne {a b r : ℝ} (hab : a < b) (e : fall a b r ≠ 0) : r < b := by
  by_contra! h
  exact e (step_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hab.le)))

lemma star_fan (_hl : 0 < l) (ht : q < t) (hu : t ≤ 1/100) {g : ℝ}
    (h : star S l q t g x v ≠ 0) : Fan l (1/100) x v := by
  intro i
  have a := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) i (Finset.mem_univ _)
  refine ⟨(fall_ne ht (left_ne_zero_of_mul (left_ne_zero_of_mul a))).le.trans hu,
    (fall_ne ht (right_ne_zero_of_mul (left_ne_zero_of_mul a))).le.trans hu,?_⟩
  by_contra! n
  apply right_ne_zero_of_mul a
  apply step_zero
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg n (sq_nonneg _)).trans (by norm_num)))
    (by norm_num)

lemma fan_small (h : Fan l q x v) (hq : q ≤ 1/100) : Fan l (1/100) x v :=
  fun i => ⟨(h i).1.trans hq,(h i).2.1.trans hq,(h i).2.2⟩

lemma star_one (hl : 0 < l) (hq : q ∈ Icc (0:ℝ) (1/100)) (ht : q < t)
    (hx : Good l q S x) (hn : ∀ y ∈ S, near l x y → Good l q S y)
    (f : Fan l q x v) (all : ∀ y ∈ S, near l x y → ∃ i, v i = y) :
    star S l q t 1.31 x v = 1 := by
  have a : ∀ r ≤ q, fall q t r = 1 :=
    fun _ e => step_one ((one_le_div (by linarith : 0 < t-q)).mpr (by linarith))
  unfold Concrete.star
  rw [Finset.prod_eq_one,one_mul]
  · refine (tprod_congr ?_).trans tprod_one
    intro z
    split
    · rfl
    next e =>
      have far : 1.3*l < ‖z.val-x‖ :=
        lt_of_not_ge fun h => e (.inr (all z.val z.property ⟨fun g => e (.inl g),by linarith⟩))
      have g := no_extra hl hq hx hn z.property far
      exact step_one ((one_le_div (by norm_num : (0:ℝ) < 1.34-1.31)).mpr (by linarith))
  intro i _
  rw [a _ (f i).1,a _ (f i).2.1,one_mul,one_mul]
  have b := fan_small f hq.2
  have g := turn_large hl (b i).1 (b (i+1)).1
    (by rw [sub_sub_sub_cancel_right]; exact (b i).2.1) (b i).2.2
  exact step_one ((one_le_div (by norm_num : (0:ℝ) < 3/4-1/2)).mpr (by linarith))

lemma fan_unique (hl : 0 < l) {u : Fin 6 → Plane}
    (f : Fan l (1/100) x v) (g : Fan l (1/100) x u)
    (mem : ∀ i, Good l q S (v i)) (mem' : ∀ i, u i ∈ S)
    (hq : q ≤ 1/100) (e : u 0 = v 0) : u = v := by
  have step (i : Fin 6) (eq : u i = v i) : u (i+1) = v (i+1) := by
    have b := fan_next hl g i
    rw [eq] at b
    have c := (dist_triangle_right _ _ _).trans (add_le_add b (fan_next hl f i))
    rw [dist_sub_right,dist_eq_norm] at c
    by_contra ne
    obtain ⟨_,w,_,_,all,hw⟩ := mem (i+1)
    obtain ⟨k,hk⟩ := all _ (mem' (i+1)) ⟨ne,by linarith⟩
    have lo := (abs_le.mp (err_sq hl ((hw k).1.trans hq))).1
    rw [hk] at lo
    nlinarith [norm_nonneg (u (i+1)-v (i+1))]
  have h₁ : u 1 = v 1 := step 0 e
  have h₂ : u 2 = v 2 := step 1 h₁
  have h₃ : u 3 = v 3 := step 2 h₂
  have h₄ : u 4 = v 4 := step 3 h₃
  have h₅ : u 5 = v 5 := step 4 h₄
  funext i
  fin_cases i <;> assumption

abbrev Spokes (S : Set Plane) (x : Plane) :=
  {y : Fin 6 → Plane // Function.Injective y ∧ ∀ i, y i ∈ S ∧ y i ≠ x}

lemma six (hl : 0 < l) (h₀ : 0 ≤ q) (ht : q < t) (hu : t ≤ 1/100)
    (hx : Good l q S x) (hn : ∀ y ∈ S, near l x y → Good l q S y) :
    (∑' y : Spokes S x, star S l q t 1.31 x y.val) = 6 := by
  have hq := ht.le.trans hu
  obtain ⟨v,inj,mem,all,test⟩ := hx.2
  let rot (k : Fin 6) : Spokes S x :=
    ⟨fun i => v (k+i),fun _ _ e => add_left_cancel (inj e),
      fun i => ⟨(mem _).1,(mem _).2.1⟩⟩
  have ri : Function.Injective rot := by
    intro i k e
    simpa [rot] using inj (congrArg (fun y : Spokes S x => y.val 0) e)
  have f (k) : Fan l q x (rot k).val := by
    intro i
    simpa only [rot,add_assoc] using test (k+i)
  have val (k) : star S l q t 1.31 x (rot k).val = 1 := by
    apply star_one hl ⟨h₀,hq⟩ ht hx hn (f k)
    intro z hz nz
    obtain ⟨i,rfl⟩ := all z hz nz
    exact ⟨i-k,by simp [rot]⟩
  rw [tsum_eq_sum (s := Finset.univ.image rot),Finset.sum_image ri.injOn]
  · simp only [val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,mul_one]
  intro y out
  by_contra e
  have g := star_fan hl ht hu e
  have len := (abs_le.mp (err_sq hl (g 0).1)).2
  have d := y.property.2 0
  obtain ⟨k,ek⟩ := all _ d.1 ⟨d.2,by nlinarith⟩
  have eq := fan_unique hl (fan_small (f k) hq) g (fun i => hn _ (mem (k+i)).1 (mem _).2)
    (fun i => (y.property.2 i).1) hq (by simp [rot,ek])
  exact out (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Subtype.ext eq.symm⟩)

variable {a : Params} {j : ℕ}

lemma tol_small (hτ : a.τ ∈ Ioc (0:ℝ) (1/100)) (i : ℕ) :
    a.tol i ∈ Icc (0:ℝ) (1/100) ∧ a.tol i < a.tol (i+1) := by
  have h := hτ.1
  have le : 1/((i:ℝ)+1) ≤ 1 := (one_div_le_one_div_of_le one_pos
    (by simp : (1:ℝ) ≤ (i:ℝ)+1)).trans_eq (by norm_num)
  have t : 1/((i:ℝ)+1+1) < 1/((i:ℝ)+1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simp only [Params.tol,Nat.cast_add,Nat.cast_one]
  exact ⟨⟨by nlinarith,by nlinarith [hτ.2,show 0 < 1/((i:ℝ)+1) by positivity]⟩,
    by nlinarith⟩

theorem trigger_off (hl : 0 < l) (hτ : a.τ ∈ Ioc (0:ℝ) (1/100))
    (hx : Good l (a.tol j) S x) (hn : ∀ y ∈ S, near l x y → Good l (a.tol j) S y) :
    trigger a l j S (x,∅) = 0 := by
  obtain ⟨⟨h,_⟩,ht⟩ := tol_small hτ j
  have e := six hl h (by linarith : a.tol j < (a.tol j+a.tol (j+1))/2)
    (by linarith [(tol_small hτ (j+1)).1.2]) hx hn
  simp only [trigger,Finset.notMem_empty,false_and,exists_false,↓reduceIte,e]
  norm_num

lemma detected {p : Period} {ν : Channel} {A : Cloud} {s : ℕ → ℝ}
    (h : 0 < old a s j p ν A) : detect a j (s j) p ν (ν.2.1 ∪ A) ≠ 0 := by
  intro e
  have off : weight a s j p ν A true = 0 := by simp [weight,e]
  simp [old,off] at h

theorem trigger_exists {p : Period} {ν : Channel} {A : Cloud} {s : ℕ → ℝ}
    (h : 0 < old a s j p ν A) (hz : 0 < a.cz*(a.R j:ℝ)) :
    ‖ν.1-centre (a.R j) p ν‖ ≤ 2*(a.cz*a.R j) ∧
    ∃ x ∈ ν.2.1 ∪ A, ‖liftAt p ν.1 x.1-centre (a.R j) p ν‖ ≤ 2*(a.cz*a.R j) ∧
      trigger a (s j) j (support p (ν.2.1 ∪ A)) x ≠ 0 := by
  have e := detected h
  simp only [detect,mul_ne_zero_iff] at e
  refine ⟨cap_support hz e.1.2,?_⟩
  by_contra! bad
  apply e.2
  rw [Finset.prod_eq_one,sub_self]
  intro x hx
  by_cases z : cap (a.cz*a.R j) ‖liftAt p ν.1 x.1-centre (a.R j) p ν‖ = 0
  · rw [z,zero_mul,sub_zero]
  rw [bad x hx (cap_support hz z),mul_zero,sub_zero]

end Orient.Swap.Str

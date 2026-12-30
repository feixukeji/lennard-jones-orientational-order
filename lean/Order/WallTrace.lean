import Order.DynamicOffset

/-! Trace of the wall force in coordinates orthonormal for the
physical metric. Only deleted walls require the full contrast. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol

variable {b : Record} {p : Period} {y : b.Space} {l q c C t B : ℝ} {G : Net b p y l q}
    {m n d : ℕ} {I J : Finset (TestIndex b m)} {a : Params} {F : b.Space → ℝ}

def wallFunctional (G : Net b p y l q) (A : Frames b) (a : Params) (n : ℕ)
    (I J : Finset (TestIndex b m)) (x : InputVec b) : InputVec b →L[ℝ] ℝ :=
  ∑ i ∈ I, (fderiv ℝ (Mod.penalty (Radial.join n)) (G.operator a i x)).comp
    (G.wallDelta A a J i)

lemma functional_apply (G : Net b p y l q) (A : Frames b) (a : Params) (n : ℕ)
    (I J : Finset (TestIndex b m)) (x z : InputVec b) :
    G.wallFunctional A a n I J x z = G.wallScore a n I (fun i => G.wallDelta A a J i z) x := by
  simp only [wallFunctional,wallScore,_root_.sum_apply,ContinuousLinearMap.comp_apply]

lemma physical_trace (A : Frames b) (hc : 0 < c) (ht : 0 < t)
    (E : InputVec b ≃ₗ[ℝ] Vec d) (eq : ∀ z, ‖E z‖^2 = G.physicalCost A c t z)
    (L : InputVec b →L[ℝ] Vec 4) (hb : 0 ≤ B)
    (bound : ∀ z, ‖L z‖^2 ≤ B*G.gradient true (axesBack A z)) :
    (∑ i, ‖L (testDir E i)‖^2) ≤ 8*B/c := by
  refine le_trans (trace_bound E L (by positivity : 0 ≤ 2*B/c) ?_) ?_
  · intro z
    rw [eq,physicalCost]
    refine (bound _).trans ?_
    rw [mul_add]
    exact (le_of_eq (by field_simp)).trans
      (le_add_of_nonneg_right (by positivity))
  norm_num
  exact le_of_eq (by ring)

def dropPrice (J : Finset (TestIndex b m)) (i : TestIndex b m) : ℝ :=
  if i ∈ J then 64 else 0

lemma deletion_dual (A : Frames b) (hb : 0 < a.b) (hβ : 0 < a.β)
    (size : 1 ≤ a.b^2*a.β) (J : Finset (TestIndex b m)) (i : TestIndex b m)
    (ok : G.chartAt (G.root i.1) (8*2^i.2.1.val)) (hp : 0 ≤ B)
    (bound : ∀ z, ‖(G.physicalOp A a i-G.operator a i) z‖^2 ≤
      B*G.gradient true (axesBack A z)) (z : InputVec b) :
    ‖G.wallDelta A a J i z‖^2 ≤ 2*(B+dropPrice J i)*G.gradient true (axesBack A z) := by
  have nn := G.gradient_nn true (axesBack A z)
  unfold wallDelta dropPrice
  split
  · have d : 1 ≤ a.b^2*a.β*2^i.2.1.val :=
      one_le_mul_of_one_le_of_one_le size (one_le_pow₀ (by norm_num))
    have one := (G.physicalOp_dual A hb hβ i ok z).trans (mul_le_mul_of_nonneg_right
      (div_le_self (by norm_num) d) nn)
    have two := bound z
    rw [sub_apply,norm_sub_rev] at two
    have diff := norm_sub_le_norm_sub_add_norm_sub (G.operator a i z) (G.physicalOp A a i z) 0
    rw [sub_zero,sub_zero] at diff
    exact (pow_le_pow_left₀ (norm_nonneg _) diff 2).trans
      (add_sq_le.trans (by linarith only [one,two]))
  have h := bound z
  rw [sub_apply] at h
  rw [sub_apply,norm_sub_rev]
  exact h.trans (by linarith only [mul_nonneg hp nn])

theorem wall_force_family :
    ∃ K > 0, ∀ {b : Record} {p : Period} {y : b.Space} {l q c C t : ℝ} {F : b.Space → ℝ}
      {G : Net b p y l q} {m : ℕ} {I : Finset (TestIndex b m)} {a : Params} {n : ℕ},
      G.bounds false c C F → 0 < c → 0 < C → 0 < a.b → 0 < a.β → 1 ≤ a.b^2*a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ P : MassPath (G.lattice F a n I), 0 < t → ∀ A : Frames b, ∀ J ⊆ I,
      ∀ (d : ℕ) (E : InputVec b ≃ₗ[ℝ] Vec d), (∀ z, ‖E z‖^2 = G.physicalCost A c t z) →
      ∀ f : TestIndex b m → ℝ, (∀ i ∈ I, 0 ≤ f i) →
      (∀ i ∈ I, ∀ z, ‖(G.physicalOp A a i-G.operator a i) z‖^2 ≤
        f i*G.gradient true (axesBack A z)) →
      ∃ g : ForceFamily (P.energy t) (probability (P.energy t)),
        g.expense ≤ (32/c)*((∑ i ∈ I, wallPrice a c t K i*f i) + 64*K*J.card) ∧
        (∀ v, g.penalty v = G.physicalCost A c t v) ∧
        ∀ z v, g.eval z v = G.wallFunctional A a n I J z v := by
  obtain ⟨K,hK,est⟩ := wall_variance
  refine ⟨K,hK,?_⟩
  intro b p y l q c C t F G m I a n bound hc hC hb hβ size ok P ht A J sub d E eq f hn cost
  let L := G.wallDelta A a J
  let rate := wallPrice (b := b) (m := m) a c t K
  let bill (j : Fin d) := ∑ i ∈ I, 2*rate i * ‖L i (testDir E j)‖^2
  have price (j) : ∃ T : ForceTest (P.energy t) (probability (P.energy t))
      (fun x => G.wallFunctional A a n I J x (testDir E j)), T.expense ≤ bill j := by
    rw [show (fun x => G.wallFunctional A a n I J x (testDir E j)) =
      G.wallScore a n I (fun i => L i (testDir E j)) from funext fun _ => G.functional_apply ..]
    exact (est bound hc hC hb hβ ok P ht (fun i => L i (testDir E j))).2
  obtain ⟨g,hg,penalty,eval⟩ := linear_family E _ bill price
  refine ⟨g,hg.trans ?_,fun v => (penalty v).trans (eq v),eval⟩
  have rp (i) : 0 ≤ rate i := by unfold rate wallPrice; positivity
  have cap (i) : rate i ≤ K := by
    apply mul_le_of_le_one_right hK.le
    rw [exp_le_one_iff,neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have omitted : (∑ i ∈ I, rate i * dropPrice J i) ≤ 64*K*J.card := by
    simp only [dropPrice,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (cap i)
      (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    ring
  unfold bill
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl omitted) (by positivity))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have drop : 0 ≤ dropPrice J i := by unfold dropPrice; split <;> norm_num
  have pos := hn i hi
  have tr := physical_trace A hc ht E eq (L i) (by positivity : 0 ≤ 2*(f i+dropPrice J i))
    (deletion_dual A hb hβ size J i (ok i hi) pos (cost i hi))
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left tr (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (rp i))).trans_eq
    (by ring)

end Orient.Vib.Pinned.Net

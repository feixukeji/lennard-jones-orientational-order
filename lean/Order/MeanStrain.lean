import Order.ForwardMean
import Order.SquareLoss
import Order.LeafErrors

/-! Every face used in the comparison is inside the analytic region
at the conditional mean. The two types of faces have separate injections
into the physical vertices in the same neighbourhood. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code Mesh

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}
  {B : Book} {γ : ℝ} {b : Record} {z : b.Space} {c : Lattice} {n : ℕ}

lemma localError_nonneg (r : Run) (j : ℕ) (p : Period) (Y : Cloud) (Q : Cell) :
    0 ≤ localError r j p Y Q := by
  unfold localError
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma mean_inj (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) :
    InjOn (p.wrap ∘ current r j p X Q b z)
      {v | ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.4*side (r.a.M j) Q} := by
  intro v hv w hw eq
  obtain ⟨m,e,a,_⟩ := forward_star R hx pr hs q hv
  obtain ⟨l,f,t,_⟩ := forward_star R hx pr hs q hw
  let P := forward r j p Q X
  let T := moved p b z
  have h₁ : ‖T (P v)-ctr p Q‖ ≤ 2*width p Q := mean_near R hx q d hk rel m.1 a
  have h₂ : ‖T (P w)-ctr p Q‖ ≤ 2*width p Q := mean_near R hx q d hk rel l.1 t
  have close : Code.gauge p (T (P v)-T (P w)) < p.L / 2 := by
    rw [norm_sub_rev] at h₂
    apply (gauge_bound p _).trans_lt
    linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (T (P v)) (ctr p Q) (T (P w)),
      width_small hx (vertex_reg q),p.pos]
  have zero : Code.gauge p (T (P w)-T (P w)) < p.L / 2 := (gauge_bound p _).trans_lt
    (by rw [sub_self,norm_zero]; linarith [p.pos])
  change p.wrap (T (P v)) = p.wrap (T (P w)) at eq
  have same : T (P v) = T (P w) := by
    rw [← liftAt_eq close,← lift_wrap,eq,lift_wrap,liftAt_eq zero]
  have gap := (moves d R.valid hx rel).2 _ m.1 _ l.1
  change ‖(T (P v)-T (P w))-(P v-P w)‖ ≤ r.a.ε * ‖P v-P w‖ at gap
  rw [same,sub_self,zero_sub,norm_neg] at gap
  have u : P v = P w := by
    by_contra ne
    exact gap.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr ne) (by linarith [R.int.2.1]))
  exact e.symm.trans ((congrArg (Code.atlas r j p Q X) u).trans f)

private lemma sum_errors {Y : Cloud} {P : Patch} {I : Type} {S : Finset I} {f : I → Lattice}
    (q : Q ∈ vertices r j p X) (inj : InjOn (p.wrap ∘ P ∘ f) ↑S)
    (m : ∀ i ∈ S, P (f i) ∈ support p Y ∧ ‖P (f i)-ctr p Q‖ ≤ 2*width p Q ∧
      Good (r.spacing j) r.a.analytic (support p Y) (p.wrap (P (f i)))) :
    ∑ i ∈ S, errorAt r j p Y (p.wrap (P (f i))) ≤ localError r j p Y Q := by
  choose! a ma ea using fun i hi => support_wrap (m i hi).1
  have sub : S.image a ⊆ Y := Finset.image_subset_iff.mpr ma
  have ia : InjOn a ↑S := fun i hi j hj e =>
    inj hi hj ((ea i hi).symm.trans ((congrArg Prod.fst e).trans (ea j hj)))
  unfold localError
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => by split_ifs <;> positivity))
  rw [Finset.sum_image ia]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨_,h,g⟩ := m i hi
  have near : sepDist p (ctr p Q) (p.wrap (P (f i))) ≤ 2*width p Q := by
    rw [p.sep_symm,← p.wrap_eq (centre_domain (vertex_reg q).1),p.sep_wrap]
    exact (p.sep_le_norm _ _).trans h
  rw [ea i hi,ite_eq_left near,errorAt,ite_eq_left g,ite_eq_left g]

set_option maxHeartbeats 600000 in
theorem square_strain (R : Ready r j) (hx : r.admissible j p X) (pr : Predictions r j p X)
    (hs : prec r.a ≤ 1/1000) (q : Q ∈ vertices r j p X)
    (d : Discrete r j B γ p X b) (hk : b.K = fixed r j p X)
    (rel : b.rel p r.a.ε b.lift z) (mar : StarMargin r.a) (ha : r.a.analytic ≤ 1/1000)
    (bound : ∀ v, insideSquare c n v → ‖triPoint 1 v-drawn r j p X Q‖ ≤ 1.4*side (r.a.M j) Q) :
    let P := current r j p X Q b z
    sumFaces n (window (Mesh.sample P (r.spacing j) 0 false) c) strain ≤
      288*localError r j p (b.placed p z) Q := by
  intro P
  let Y := b.placed p z
  let E := fun v => errorAt r j p Y (p.wrap (P v))
  let A := fun i : ℕ × ℕ => c+lo i.1 i.2
  let D := fun i : ℕ × ℕ => c+hi i.1 i.2
  have lower (i) (m : i ∈ Mesh.square n) : insideSquare c n (A i) := by
    obtain ⟨f,g⟩ := index.mp m
    simp only [A,insideSquare,lo,Prod.fst_add,Prod.snd_add]; omega
  have upper (i) (m : i ∈ Mesh.square n) : insideSquare c n (D i) := by
    obtain ⟨f,g⟩ := index.mp m
    simp only [D,insideSquare,hi,Prod.fst_add,Prod.snd_add]; omega
  have star (v) (m : insideSquare c n v) :=
    mean_star R hx pr hs q d hk rel mar ha _ (bound v m)
  have total (f : ℕ × ℕ → Lattice) (inj : Function.Injective f)
      (m : ∀ i ∈ Mesh.square n, insideSquare c n (f i)) :
      ∑ i ∈ Mesh.square n, E (f i) ≤ localError r j p Y Q := by
    refine sum_errors (f := f) (P := P) q ?_ ?_
    · exact fun i mi j mj e => inj (mean_inj R hx pr hs q d hk rel
        (bound _ (m i mi)) (bound _ (m j mj)) e)
    intro i mi
    obtain ⟨a,t,l,_⟩ := star _ (m i mi)
    exact ⟨a,t,l⟩
  have ai : Function.Injective A := by
    intro i k e; simpa [A,lo,Prod.ext_iff] using e
  have di : Function.Injective D := by
    intro i k e; simpa [D,hi,Prod.ext_iff] using e
  refine le_trans (b := ∑ i ∈ Mesh.square n, (144*E (A i)+144*E (D i))) ?_ ?_
  · apply Finset.sum_le_sum
    intro i mi
    obtain ⟨a,u,e⟩ := (star _ (lower i mi)).2.2.2
    obtain ⟨b,v,t⟩ := (star _ (upper i mi)).2.2.2
    rw [face_window,reverse_window]
    unfold E
    rw [← e,← t]
    exact add_le_add (strain_low (spacing_pos hx) (by rw [turn_id]; exact u))
      (strain_high (spacing_pos hx) (by rw [turn_id]; exact v))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [total A ai lower,total D di upper]

end Orient.Rec.Fibre

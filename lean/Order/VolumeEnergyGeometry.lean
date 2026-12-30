import Order.VolumeEnergyTuples
import Order.VolumeCompletionGeometry

/-! Both period cells read the same finite configuration in the disc.
The integration centre itself need not be a central representative. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Evo.Volume.Energy
open Concrete Thin Swap.End

variable {r : Run} {j k : ℕ} {d : Disc} {p : Period} {u z : Plane} {R : ℝ}
  {x : Args k} {σ : Fin k → Bits} {I J : Finset (Fin k)} {A : Cloud}

lemma dist_eq (hp : 8*R ≤ p.L) {a b : Plane} (ha : a ∈ Metric.closedBall z R)
    (hb : b ∈ Metric.closedBall z R) : sepDist p a b = ‖a-b‖ := by
  have t := dist_triangle_right a b z
  rw [dist_eq_norm a b] at t
  have h := d_short (p := p) (x := a) (y := b) (v := 0)
    (by rw [p.shift_zero,add_zero]; linarith [p.pos,Metric.mem_closedBall.mp ha,
      Metric.mem_closedBall.mp hb])
  rwa [p.shift_zero,add_zero] at h

lemma centre_eq (hp : 8*R ≤ p.L) {a : Plane} (ha : a ∈ Metric.closedBall z R)
    (hu : u ∈ Metric.closedBall z R) : sepDist p a (p.wrap u) = ‖a-u‖ := by
  rw [← p.sep_wrap a (p.wrap u),p.wrap_eq (p.wrap_spec u).1,p.sep_wrap,dist_eq hp ha hu]

lemma nn_weight (d : Disc) (x : Plane) : 0 ≤ weight d x := by unfold weight; positivity

lemma common_ball (m : u ∈ common r.a j d) : u ∈ Metric.closedBall d.z d.R := by
  have h := Swap.K_large r.a
  exact Metric.closedBall_subset_closedBall (sub_le_self _ (show 0 ≤ 2*nearRadius r.a j by
    unfold nearRadius; positivity)) m

lemma right_length (d : Disc) : 8*d.R ≤ d.q.L :=
  (mul_le_mul_of_nonneg_left d.nested (by norm_num : (0:ℝ) ≤ 8)).trans d.right

lemma iso_ball (e : Plane ≃ᵢ Plane) {a : Plane} (h : a ∈ Metric.closedBall z R) :
    e a ∈ Metric.closedBall (e z) R := by rw [Metric.mem_closedBall,e.dist_eq]; exact h

lemma Tuple.left (h : Tuple r j d x σ) : x ∈ SectorSpace.domain r d.p k :=
  Gas.near_sep d.left h.ball h.sep

lemma Tuple.right (h : Tuple r j d x σ) : d.e ∘ x ∈ SectorSpace.domain r d.q k := by
  apply Gas.near_sep (right_length d) (z := d.e d.z) (fun i => iso_ball _ (h.ball i))
  intro i l ne
  rw [← dist_eq_norm,d.e.dist_eq,dist_eq_norm]
  exact h.sep _ _ ne

lemma Tuple.centre (h : Tuple r j d x σ) (m : u ∈ common r.a j d) (i : Fin k) :
    sepDist d.p (x i) (d.p.wrap u) = ‖x i-u‖ ∧
    sepDist d.q ((d.e ∘ x) i) (d.q.wrap (d.e u)) = ‖x i-u‖ := by
  have hu := common_ball m
  refine ⟨centre_eq d.left (h.ball i) hu,?_⟩
  rw [Function.comp_apply,centre_eq (right_length d) (iso_ball d.e (h.ball i)) (iso_ball d.e hu),
    ← dist_eq_norm,d.e.dist_eq,dist_eq_norm]

lemma near_weight (m : u ∈ common r.a j d) {a : Plane}
    (near : ‖a-u‖ ≤ 2*K₀ r.a*r.a.R j) : weight d a ≤ 16 * weight d u := by
  have hu : ‖u-d.z‖ ≤ d.R - 2 * nearRadius r.a j := by
    simpa only [common,Metric.mem_closedBall,dist_eq_norm] using m
  have hk := Swap.K_large r.a
  have kr : 0 ≤ K₀ r.a*r.a.R j := by positivity
  unfold nearRadius at hu
  have h := norm_sub_le_norm_sub_add_norm_sub a u d.z
  have aux (L : ℝ) (le : d.R ≤ L) :
      1/(1+L-‖a-d.z‖)^4 ≤ 16 * (1/(1+L-‖u-d.z‖)^4) := by
    have ha : 0 < 1+L-‖a-d.z‖ := by linarith
    have hb : 0 < 1+L-‖u-d.z‖ := by linarith
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (16:ℝ) = 2^4 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ hb.le (by linarith) _
  rw [weight,weight,mul_add]
  exact add_le_add (aux _ le_rfl) (aux _ d.nested)

private lemma in_disc (h : Tuple r j d x σ) (v : Valid r j d x σ J A)
    (a) (ha : a ∈ raw x σ J ∪ A) : a.1 ∈ Metric.closedBall d.z d.R := by
  rcases Finset.mem_union.mp ha with ha|ha
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact h.ball i
  exact v.ball _ ha

private lemma wrap_inj {X : Cloud} {η : ℝ} (hp : 8*R ≤ p.L) (hη : 0 < η)
    (ball : ∀ a ∈ X, a.1 ∈ Metric.closedBall z R) (sep : separated none η X) :
    InjOn (Swap.End.rep p) ↑X := by
  intro a ha b hb e
  by_contra ne
  have h : η < ‖a.1-b.1‖ := sep a ha b hb ne
  have eq : p.wrap a.1 = p.wrap b.1 := congrArg Prod.fst e
  rw [← dist_eq hp (ball _ ha) (ball _ hb),← p.sep_wrap,eq,p.sep_self] at h
  exact hη.not_ge h.le

private lemma wrap_sets {X Y : Cloud} {η : ℝ} (hp : 8*R ≤ p.L) (hη : 0 < η)
    (ball : ∀ a ∈ X ∪ Y, a.1 ∈ Metric.closedBall z R) (sep : separated none η (X ∪ Y))
    (dis : Disjoint X Y) : separated p η (down p X ∪ down p Y) ∧
      Disjoint (down p X) (down p Y) := by
  constructor
  · rw [← down_union]
    intro a ha b hb ne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
    change η < sepDist p (p.wrap i.1) (p.wrap l.1)
    rw [p.sep_wrap,dist_eq hp (ball _ hi) (ball _ hl)]
    exact sep i hi l hl (by rintro rfl; contradiction)
  refine Finset.disjoint_left.mpr fun _ hx hy => ?_
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hy
  have e := wrap_inj hp hη ball sep (Finset.mem_union_left _ ha)
    (Finset.mem_union_right _ hb) (ea.trans eb.symm)
  exact Finset.disjoint_left.mp dis ha (e.symm ▸ hb)

lemma sites_eq (p : Period) (x : Args k) (σ : Fin k → Bits) (J : Finset (Fin k)) :
    Flow.sites p σ x J = down p (raw x σ J) := by
  rw [Flow.sites,down_rep,raw,Finset.image_image]
  rfl

lemma raw_act (e : Plane ≃ᵢ Plane) (x : Args k) (σ : Fin k → Bits) (J : Finset (Fin k)) :
    raw (e ∘ x) σ J = act e (raw x σ J) := by
  rw [act,raw,raw,Finset.image_image]
  rfl

lemma regions (hη : 0 < r.a.η) (h : Tuple r j d x σ)
    (a : alignedChange r j d u x σ I J A) :
    Flow.regional r j d.p (d.p.wrap u) x σ I J (down d.p A) ∧
    Flow.regional r j d.q (d.q.wrap (d.e u)) (d.e ∘ x) σ I J (down d.q (act d.e A)) := by
  have v := valid a
  have bd := in_disc h v
  have left := wrap_sets d.left hη bd v.sep v.dis
  have right : separated d.q r.a.η (down d.q (act d.e (raw x σ J)) ∪ down d.q (act d.e A)) ∧
      Disjoint (down d.q (act d.e (raw x σ J))) (down d.q (act d.e A)) := by
    apply wrap_sets (right_length d) hη (z := d.e d.z) _ _ (act_disjoint _ v.dis)
    · rw [← act_union]
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact iso_ball _ (bd b hb)
    rw [← act_union]
    exact act_separation _ v.sep
  have dist (p : Period) (y z : Plane) : sepDist p y (p.wrap z) ≤ ‖y-z‖ := by
    rw [← p.sep_wrap y (p.wrap z),p.wrap_eq (p.wrap_spec z).1,p.sep_wrap]
    exact p.sep_le_norm _ _
  constructor
  · unfold Flow.regional
    rw [sites_eq]
    refine ⟨a.1,fun i hi => (dist _ _ _).trans (a.2.1 i hi),?_,down_dom _ _,left⟩
    intro y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
    exact (d.p.sep_wrap _ _).trans_le ((d.p.sep_le_norm _ _).trans (a.2.2.1 b hb))
  unfold Flow.regional
  rw [sites_eq,raw_act]
  refine ⟨a.1,?_,?_,down_dom _ _,right⟩
  · intro i hi
    refine (dist _ _ _).trans ?_
    rw [Function.comp_apply,← dist_eq_norm,d.e.dist_eq,dist_eq_norm]
    exact a.2.1 _ hi
  intro y hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hc
  change sepDist d.q (d.q.wrap (d.e b.1)) (d.q.wrap (d.e u)) ≤ _
  rw [d.q.sep_wrap]
  refine (d.q.sep_le_norm _ _).trans ?_
  rw [← dist_eq_norm,d.e.dist_eq,dist_eq_norm]
  exact a.2.2.1 _ hb

lemma size (s : Flow.Exponent.Scale r j d.p) (h : Tuple r j d x σ)
    (a : alignedChange r j d u x σ I J A) :
    (A.card:ℝ) + ((I \ J).card:ℝ) ≤ 2 * Flow.packing r.a * (r.a.R j:ℝ)^2 := by
  have v := valid a
  have inj := wrap_inj d.left s.eta v.ball (show separated none r.a.η A from
    fun _ hm _ hn => v.sep _ (Finset.mem_union_right _ hm) _ (Finset.mem_union_right _ hn))
  have b := Flow.Exponent.counts s (d.p.wrap_spec u).1 h.left (regions s.eta h a).1
  rwa [down_rep,Finset.card_image_of_injOn inj] at b

end Orient.Evo.Volume.Energy

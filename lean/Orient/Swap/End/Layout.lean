import Orient.Swap.End.Gap

/-! Geometry needed for both the smooth split and finite-range functionals. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.End

def Parts.lift (s : Parts) (b : Period) (z : Plane) : Parts :=
  ⟨up b z s.D,up b z s.I,up b z s.M,up b z s.O,s.F⟩

def raw (R : ℕ) (Y : Patch) (e : Seam) (F : Cloud) : Parts :=
  ⟨e.core ∪ sites Y (centreSet R e.oldCore), sites Y (inner R),sites Y (body R),
    sites Y (outer R),F⟩

structure Layout (s : Parts) (b : Period) (z : Plane) (η d L : ℝ) : Prop where
  apart : s.apart
  sep : separated b η s.whole
  dom : ∀ u ∈ s.whole, u.1 ∈ b.domain
  small : ∀ x ∈ up b z s.base, ‖x.1-z‖ ≤ 9*L
  farD : ∀ x ∈ s.D, ∀ y ∈ s.M ∪ (s.O ∪ s.F), d ≤ sepDist b y.1 x.1
  farF : ∀ x ∈ s.I ∪ s.M, ∀ y ∈ s.F, d ≤ sepDist b y.1 x.1

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}
  {X : Cloud} {z : Plane} {w : Lattice}

lemma up_down (h : ∀ x ∈ X, ‖x.1-z‖ ≤ p.L/8) : up p z (down p X) = X := by
  rw [up,down,Run.move,Finset.image_image]
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  exact fun _ hx => Prod.ext (lift_wrap (h _ hx)) rfl

lemma regions {R : ℕ} {o t : Bool}
    (h : w ∈ centreSet R o ∪ ((inner R ∪ body R) ∪ outer R)) :
    w ∈ supplied R o t ∧ rad w ≤ 5*R := by
  simp only [centreSet,inner,body,outer,bandSet,Finset.mem_filter,Finset.mem_union,supplied] at h ⊢
  grind

namespace Context
variable (c : Context a U j p q ν) (he : e ∈ (run a U).seams j p ν)
include c he

lemma lift_base :
    let r := run a U
    let s := pieces r j p q ν e
    let b := seamPeriod p q e
    let z := centre (a.R j) p ν
    let t := raw (a.R j) (seamField r j p ν e) e s.F
    s.lift b z = t ∧ ∀ x ∈ up b z s.base, ‖x.1-z‖ ≤ 9*length r j := by
  intro r s b z t
  have bound (x) (hx : x ∈ t.base) : ‖x.1-z‖ ≤ 9*length r j := by
    simp only [Parts.base,t,raw,Finset.union_assoc] at hx
    rcases Finset.mem_union.mp hx with hy|hy
    · exact (c.core he (Finset.mem_image_of_mem Prod.fst hy)).1
    rw [← sites_union,← sites_union,← sites_union] at hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    rw [← Finset.union_assoc (inner _) (body _) (outer _)] at hv
    obtain ⟨h,g⟩ := regions (t := e.periodic) hv
    exact c.near_centre he h g
  have undo (X) (h : X ⊆ t.base) : up b z (down b X) = X :=
    up_down fun _ hx => (bound _ (h hx)).trans (by
      linarith [show 100*length r j ≤ b.L from c.long e,show 0 < length r j from c.lp])
  have eq : s.lift b z = t := by
    change Parts.mk (up b z (down b t.D)) (up b z (down b t.I))
      (up b z (down b t.M)) (up b z (down b t.O)) t.F = t
    rw [undo t.D Finset.subset_union_left,
      undo t.I (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_right)),
      undo t.M (Finset.subset_union_right.trans (Finset.subset_union_left.trans
        Finset.subset_union_right)),
      undo t.O (Finset.subset_union_right.trans Finset.subset_union_right)]
  refine ⟨eq,?_⟩
  have e' : up b z s.base = (s.lift b z).base := by simp only [Parts.lift,Parts.base,up_union]
  rw [e',eq]
  exact bound

lemma far_core :
    let r := run a U
    let b := seamPeriod p q e
    let s := pieces r j p q ν e
    ∀ x ∈ s.D, ∀ y ∈ s.M ∪ (s.O ∪ s.F), width a j ≤ sepDist b y.1 x.1 := by
  intro r b s x hx y hy
  let Y := seamField r j p ν e
  let R := a.R j
  let N := length r j
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  have H : ‖u.1-centre R p ν‖ ≤ 9*N ∧ coord a j p ν u.1 ≤ (1+0.002)*N := by
    rcases Finset.mem_union.mp hu with h|h
    · exact c.core he (Finset.mem_image_of_mem Prod.fst h)
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have mem := regions (t := e.periodic) (Finset.mem_union_left _ hv)
    have low : rad v < a.R j := (band_mem.mp hv).2.2
    exact ⟨c.near_centre he mem.1 mem.2,c.high he mem.1 (by rw [one_mul]; exact_mod_cast low.le)⟩
  rw [← Finset.union_assoc] at hy
  rcases Finset.mem_union.mp hy with h|h
  · change y ∈ down b (sites Y (body R)) ∪ down b (sites Y (outer R)) at h
    rw [← down_union,← sites_union] at h
    obtain ⟨u',hu',rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu'
    have mem : v ∈ supplied R e.oldCore e.periodic ∧ 2*R ≤ rad v := by
      simp only [body,outer,bandSet,Finset.mem_filter,Finset.mem_union,supplied] at hv ⊢
      grind
    apply away_wrap
    apply c.far_shift e H.1 (seam_range c.toBandSize c.cold he mem.1)
    have lo := c.low he mem.1 (by exact_mod_cast mem.2 : (2:ℝ)*a.R j ≤ rad v)
    exact le_trans (by change coord a j p ν u.1 + _ ≤ (2-0.002)*N
                       linarith [H.2,show 0 < N from c.lp,show width a j ≤ N/40 from c.bounds.2]) lo
  apply c.far_last he H.1 (H.2.trans (mul_le_mul_of_nonneg_right (by norm_num) c.lp.le)) _ y h
  intro ht
  have mem : (b.wrap u.1,u.2) ∈ e.physical := by
    rw [physical_eq c.ref c.angle_eq he,labels_union,sites_union,down_union]
    rcases Finset.mem_union.mp hu with hu|hu
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩))
  rw [show b = p by simp [b,seamPeriod,ht]] at mem
  exact (prescribed he ht).2.2.1 _ mem

lemma far_outer :
    let r := run a U
    let b := seamPeriod p q e
    let s := pieces r j p q ν e
    ∀ x ∈ s.I ∪ s.M, ∀ y ∈ s.F, width a j ≤ sepDist b y.1 x.1 := by
  intro r b s x hx
  let Y := seamField r j p ν e
  let R := a.R j
  change x ∈ down b (sites Y (inner R)) ∪ down b (sites Y (body R)) at hx
  rw [← down_union,← sites_union] at hx
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
  have mem : v ∈ supplied R e.oldCore e.periodic ∧ 2*rad v < 9*R := by
    simp only [inner,body,bandSet,Finset.mem_filter,Finset.mem_union,supplied] at hv ⊢
    grind
  have hi : 2*(rad v:ℝ) < 9*a.R j := by exact_mod_cast mem.2
  have h := c.high he mem.1 (by linarith : (rad v:ℝ) ≤ 4.5*a.R j)
  apply c.far_last he (c.near_centre he mem.1 (by have := mem.2; omega))
    (h.trans (mul_le_mul_of_nonneg_right (by norm_num) c.lp.le))
  exact fun t => (prescribed_polygon he t mem.1).1

theorem layout (sep : separated (seamPeriod p q e) a.η (seamCloud ν e))
    (dom : ∀ x ∈ seamCloud ν e, x.1 ∈ (seamPeriod p q e).domain) :
    Layout (pieces (run a U) j p q ν e) (seamPeriod p q e) (centre (a.R j) p ν)
      a.η (width a j) (length (run a U) j) :=
  ⟨pieces_apart c.ref c.angle_eq he,by rw [whole_eq c.ref c.angle_eq he]; exact sep,
    by rw [whole_eq c.ref c.angle_eq he]; exact dom,(c.lift_base he).2,c.far_core he,c.far_outer he⟩

end Context
end Orient.Swap.End

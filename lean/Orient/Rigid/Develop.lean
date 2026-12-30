import Orient.Rigid.Match
import Orient.Rigid.Inverse

open LJ LJ.Local Set Metric
noncomputable section
namespace Orient.Rigid

open Patch

variable {q u : ℝ} {S : Set Plane} {z : Plane}

lemma link_square (h₀ : 0 ≤ q) (hq : q ≤ 1/10000)
    (p : Plane) (A : Patch) (r : Plane) (B : Patch) (x : Plane) (C : Patch) (y : Plane) (D : Patch)
    (_a : Valid q S p A) (b : Valid q S r B) (c : Valid q S x C) (d : Valid q S y D)
    (_hpx : dist p x ≤ 1/100) (hry : dist r y ≤ 1/100)
    (_hpr : dist p r ≤ 1/100) (hxy : dist x y ≤ 1/100)
    (ac : Match q A C) (bd : Match q B D) (ab : Match q A B) : Match q C D := by
  have hd : dist D.site C.site ≤ 1.3 := by
    linarith [dist_triangle4 D.site y x C.site, dist_comm y D.site, dist_comm x y, d.2, c.2]
  apply improve h₀ hq c.1 d.1 hd
  · linarith [dist_triangle4 C.dir A.dir B.dir D.dir, dist_comm A.dir C.dir,
      ac.1, bd.1, ab.1]
  · have a₁ := Match.close h₀ ac (p := D.site) (by linarith)
    have a₂ := Match.close h₀ bd (p := D.site) (by simp)
    have a₃ := Match.close h₀ ab (p := D.site) (by
      linarith [dist_triangle4 D.site y r B.site, dist_comm y D.site, dist_comm r y, d.2, b.2])
    linarith [dist_triangle4 (C.val D.site) (A.val D.site) (B.val D.site) (D.val D.site),
      dist_comm (C.val D.site) (A.val D.site)]

theorem develop (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (hu : 10 ≤ u)
    (good : ∀ x ∈ S ∩ closedBall z (4*u), Good 1 q S x)
    (hne : (S ∩ closedBall z u).Nonempty) :
    ∃ (f : Plane → Plane) (v : Plane → Lattice),
      Looks f (47*q) (closedBall z (3*u)) ∧
      (∀ x ∈ S ∩ closedBall z u, f x = T (v x)) ∧
      (∀ p ∈ closedBall z u, ∀ i, dist (f p) (T i) ≤ 47*q →
        ∃ x ∈ S, dist p x ≤ 47*q ∧ v x = i) := by
  have sub : closedBall z u ⊆ closedBall z (3*u) := closedBall_subset_closedBall (by linarith)
  have site (p : Plane) (hp : p ∈ closedBall z (3*u)) (x : Plane) (hx : x ∈ S)
      (hd : dist p x ≤ 0.62) : Good 1 q S x := by
    refine good x ⟨hx, mem_closedBall.mpr ?_⟩
    linarith [mem_closedBall.mp hp, dist_triangle x p z, dist_comm p x]
  obtain ⟨w, hw, hw'⟩ := hne
  have fill : ∀ p ∈ closedBall z u, ∃ x ∈ S, dist p x ≤ 0.62 := by
    refine propagate (convex_closedBall _ _) (h := 1/100) (by norm_num) hw'
      ⟨w, hw, by norm_num⟩ ?_
    rintro p hp y _ hd ⟨x,hx,dx⟩
    obtain ⟨a,ha⟩ := some_fit h₀ (by linarith) (site p (sub hp) x hx dx)
    exact next_site (by linarith) ha y (by linarith [dist_triangle y p x, dist_comm p y])
  have hz : z ∈ closedBall z u := mem_closedBall_self (by linarith)
  obtain ⟨x,hx,dx⟩ := fill z hz
  obtain ⟨a,ha⟩ := some_fit h₀ (by linarith) (site z (sub hz) x hx dx)
  have init : Valid q S z ⟨x,0,a⟩ := ⟨ha,dx⟩
  obtain ⟨g,hg⟩ := spread (R := 3*u) (by linarith) (h := 1/100) (by norm_num)
    (Valid q S) (fun _ A _ B => Match q A B) init (fun _ A _ => self_match h₀ A)
    (by
      intro r _ _ g hg p hp y hy d
      have v := hg.valid _ hp
      obtain ⟨w,hw,dw⟩ := next_site (by linarith) v.1 y (by
        linarith [v.2, dist_triangle y p (g p).site, dist_comm p y])
      obtain ⟨B,hB,hf,hm⟩ := align h₀ hq v.1 (site y hy w hw dw) (by
        linarith [v.2, dist_triangle4 w y p (g p).site, dist_comm p y, dist_comm y w])
      exact ⟨B, ⟨hf, by rwa [hB]⟩, hm⟩)
    (link_square h₀ hq)
  let f := fun p => (g p).val p
  let v := fun p => (g p).label
  have point (p : Plane) (hp : p ∈ closedBall z (3*u)) (h : p ∈ S) : (g p).site = p := by
    have hv := hg.valid _ hp
    by_contra he
    linarith [site_sep (by linarith) hv.1.good h (Ne.symm he), hv.2]
  have eq (p : Plane) (hp : p ∈ closedBall z (3*u)) (h : p ∈ S) : f p = T (v p) := by
    simp [f, v, val, point p hp h]
  have looks : Looks f (47*q) (closedBall z (3*u)) := by
    intro p hp
    refine ⟨(g p).angle, ?_⟩
    intro y hy d
    have h : Match q (g p) (g y) := hg.link _ hp _ hy d
    rw [← Patch.shift, show f p = (g p).val p from rfl, dist_sub_right, dist_comm]
    exact Match.close h₀ h (by linarith [(hg.valid y hy).2])
  refine ⟨f,v,looks,fun p h => eq p (sub h.2) h.1, ?_⟩
  intro p hp i hi
  have hv := hg.valid _ (sub hp)
  have hs : (g p).site ∈ closedBall z (3*u) := mem_closedBall.mpr (by
    linarith [hv.2, dist_triangle (g p).site p z, mem_closedBall.mp hp, dist_comm p (g p).site])
  have hd : dist (f p) (T (v p)) = dist p (g p).site := by
    simp only [v,f,val,dist_eq_norm,add_sub_cancel_left,LinearIsometryEquiv.norm_map]
  have vi : v p = i := lattice_sep (by
    linarith [dist_triangle_left (T (v p)) (T i) (f p), hv.2])
  rw [vi] at hd
  have d := hd.ge.trans hi
  refine ⟨(g p).site, hv.1.good.1, d, lattice_sep ?_⟩
  rw [← eq _ hs hv.1.good.1]
  have := looks.short (sub hp) hs (by linarith)
  linarith [(abs_le.mp this).2, dist_triangle_left (f (g p).site) (T i) (f p)]

end Orient.Rigid

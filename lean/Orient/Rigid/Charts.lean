import Orient.Rigid.Develop
import Orient.Rigid.Motion

open LJ LJ.Local Metric Set
noncomputable section
namespace Orient.Rigid

private lemma unit_of_short {i : Lattice} (hne : i ≠ 0) (hdist : ‖T i‖ ≤ 1.1) : hex i = 1 := by
  have h := hd_le_norm_ev i
  unfold ev at h
  rw [triPoint_smul, norm_smul, Real.norm_of_nonneg aLJ_pos.le] at h
  have a : Real.sqrt 3 / 2 * hd i ≤ 1.1 := by
    apply le_of_mul_le_mul_left _ aLJ_pos
    linarith [mul_le_mul_of_nonneg_left hdist aLJ_pos.le]
  have s : 1.5 ≤ Real.sqrt 3 := by
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by positivity)
  have b : (hd i : ℝ) < 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) (hd i)]
  have c : hd i < 2 := by exact_mod_cast b
  have d : i.1 ≠ 0 ∨ i.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext h.1 h.2)
  unfold hex rad
  unfold hd at c
  omega

variable {q u : ℝ} {S : Set Plane} {z : Plane} {v : Plane → Lattice} {f : Plane → Plane}

private lemma edge_size (hq : q ≤ 1/100) {x y : Plane} (hg : Good 1 q S x)
    (hy : y ∈ S) (hn : near 1 x y) : 0.99 ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ 1.01 := by
  have h := abs_le.mp (length_err (norm_nonneg _) (edge_err hg hy hn))
  constructor <;> linarith [h.1,h.2]

lemma combinatorics (hq : q ≤ 1/10^24)
    (good : ∀ x ∈ S ∩ closedBall z u, Good 1 q S x)
    (eq : ∀ x ∈ S ∩ closedBall z u, f x = T (v x))
    (ha : Almost f (47*q) (closedBall z u)) :
    let D := S ∩ closedBall z u
    InjOn v D ∧ (∀ x ∈ D, ∀ y ∈ D, near 1 x y ↔ hex (v y - v x) = 1) := by
  let D := S ∩ closedBall z u
  have metric (x : Plane) (hx : x ∈ D) (y : Plane) (hy : y ∈ D) :
      |‖T (v y - v x)‖ - ‖y-x‖| ≤ 0.001*(‖y-x‖+1) := by
    have h := ha y hy.2 x hx.2
    rw [eq _ hy, eq _ hx, dist_eq_norm, dist_eq_norm, triPoint_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have inj : InjOn v D := by
    intro x hx y hy h
    by_contra hn
    have s := site_sep (by linarith) (good _ hy) hx.1 hn
    rw [dist_eq_norm] at s
    have b := metric y hy x hx
    rw [h, sub_self, show T 0 = 0 from triPoint_zero 1, norm_zero] at b
    linarith [(abs_le.mp b).1]
  refine ⟨inj, ?_⟩
  intro x hx y hy
  obtain ⟨lo,hi⟩ := abs_le.mp (metric x hx y hy)
  constructor
  · intro hn
    exact unit_of_short (sub_ne_zero.mpr (fun h => hn.1 (inj hy hx h)))
      (by linarith [(edge_size (by linarith) (good _ hx) hy.1 hn).2])
  · intro h
    obtain ⟨k,hk⟩ := hex_one.mp h
    rw [hk, unit_norm] at lo
    refine ⟨?_, by linarith⟩
    rintro rfl
    rw [sub_self] at h
    exact absurd h (by decide)

lemma signs (hq : q ≤ 1/10^24)
    (good : ∀ x ∈ S ∩ closedBall z u, Good 1 q S x)
    (eq : ∀ x ∈ S ∩ closedBall z u, f x = T (v x))
    (ha : Almost f (47*q) (closedBall z u)) (hf : Looks f (47*q) (closedBall z u)) :
    let D := S ∩ closedBall z u
    ∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ D, near 1 x y → near 1 x w → near 1 y w →
      0 < Local.cross (y-x) (w-x) →
      0 < Local.cross (T (v y-v x)) (T (v w-v x)) := by
  intro D x hx y hy w hw a b c hp
  have h := orientation (convex_closedBall _ _) hf ha (by linarith) (R := 1) le_rfl hx.2
    (edge_size (by linarith) (good _ hx) hy.1 a)
    (edge_size (by linarith) (good _ hx) hw.1 b)
    (by rw [dist_comm,dist_eq_norm,sub_sub_sub_cancel_right]
        exact edge_size (by linarith) (good _ hy) hw.1 c) hp
    (by simpa using hy.2) (by simpa using hw.2)
  simpa only [one_smul, add_sub_cancel, eq x hx, eq y hy, eq w hw, triPoint_sub] using h

/-- The vertex statement only requires uniform local strain. In this case the
two finite continuation arguments also give the needed metric estimates. -/
theorem charts : Charts := by
  refine ⟨1/10^24, 10^10, by norm_num, by norm_num, ?_⟩
  intro q h₀ hq S z u hu good D hne
  have hu' : 0 < u := by linarith
  have he : 47*q ≤ 1/10^10 := by linarith
  have hq' : q ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt h₀.le, Real.sqrt_nonneg q]
  have sub : closedBall z u ⊆ closedBall z (3*u) := closedBall_subset_closedBall (by linarith)
  obtain ⟨f,v,hf,eq,hit⟩ := develop h₀.le (by linarith) hu good hne
  obtain ⟨back,ha⟩ := inverse_bounds hu (by positivity) he hf
  have looks : Looks f (47*q) (closedBall z u) := by
    intro x hx
    obtain ⟨a,h⟩ := hf x (sub hx)
    exact ⟨a,fun y hy => h y (sub hy)⟩
  have g (x : Plane) (hx : x ∈ D) := good x ⟨hx.1, closedBall_subset_closedBall
    (show u ≤ 4*u by linarith) hx.2⟩
  obtain ⟨a,h⟩ := motion (by positivity) he hu ha looks
  obtain ⟨inj,edges⟩ := combinatorics hq g eq ha
  refine ⟨v, f z, a, inj, ?_, ?_, edges, signs hq g eq ha looks⟩
  · intro x hx
    change ‖T (v x) - _‖ ≤ _
    rw [← eq x hx]
    exact (h x hx.2).trans (mul_le_mul_of_nonneg_right (by linarith) hu'.le)
  · intro i hi
    rw [← dist_eq_norm] at hi
    have h₁ := mul_le_mul_of_nonneg_right hq' hu'.le
    have h₂ := mul_le_mul_of_nonneg_left hu h₀.le
    obtain ⟨p,hp,hb⟩ := back (T i) (mem_closedBall.mpr (by
      change dist (triPoint 1 i) (f z) ≤ _
      linarith))
    obtain ⟨x,hx,hd,r⟩ := hit p (mem_closedBall.mpr (by linarith)) i hp
    exact ⟨x, ⟨hx, mem_closedBall.mpr (by
      linarith [dist_triangle x p z, dist_comm p x])⟩, r⟩

end Orient.Rigid

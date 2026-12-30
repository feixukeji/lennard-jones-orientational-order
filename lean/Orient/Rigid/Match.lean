import Orient.Rigid.Star

open LJ LJ.Local Metric
noncomputable section
namespace Orient.Rigid

structure Patch where
  site : Plane
  label : Lattice
  angle : ℝ

namespace Patch

def val (A : Patch) (x : Plane) := T A.label + rotP A.angle (x - A.site)
def Valid (q : ℝ) (S : Set Plane) (x : Plane) (A : Patch) :=
  Fit q S A.site A.angle ∧ dist x A.site ≤ 0.62
def dir (A : Patch) := rotP A.angle E
def Match (q : ℝ) (A B : Patch) :=
  dist A.dir B.dir ≤ 20*q ∧ dist (rotP A.angle (B.site-A.site)) (T (B.label-A.label)) ≤ 7*q

variable {q : ℝ} {A B : Patch} {x y : Plane} {S : Set Plane}

lemma self_match (h₀ : 0 ≤ q) (A : Patch) : Match q A A := by
  simp [Match, T, triPoint_zero, h₀]

lemma at_site (A B : Patch) :
    dist (A.val B.site) (B.val B.site) =
      dist (rotP A.angle (B.site-A.site)) (T (B.label-A.label)) := by
  unfold val T
  rw [sub_self, map_zero, add_zero, ← triPoint_sub, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

lemma shift (A : Patch) (x y : Plane) :
    A.val x - A.val y = rotP A.angle (x-y) := by simp [val, ← map_sub]

lemma change_base (A B : Patch) (p : Plane) :
    dist (A.val p) (B.val p) ≤ dist (A.val B.site) (B.val B.site) +
      dist A.dir B.dir * dist p B.site := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm p, dir, dir, ← rot_gap,
    ← shift, ← shift, dist_eq_norm]
  refine le_trans ?_ (norm_add_le _ _)
  apply le_of_eq
  congr 1
  abel

lemma Match.close (h₀ : 0 ≤ q) (h : Match q A B) {p : Plane} (hp : dist p B.site ≤ 2) :
    dist (A.val p) (B.val p) ≤ 47*q := by
  have hh := change_base A B p
  rw [at_site] at hh
  linarith [h.2, mul_le_mul h.1 hp dist_nonneg (show 0 ≤ 20*q by positivity)]

private lemma angle_est (h₀ : 0 ≤ q) {v : Plane} (hv : 0.99 ≤ ‖v‖) {a b : ℝ}
    {w : Plane} (ha : dist (rotP a v) w ≤ 7*q) (hb : dist (rotP b v) w ≤ 7*q) :
    dist (rotP a E) (rotP b E) ≤ 20*q := by
  have := dist_triangle_right (rotP a v) (rotP b v) w
  rw [rot_gap] at this
  nlinarith [dist_nonneg (x := rotP a E) (y := rotP b E)]

lemma align (h₀ : 0 ≤ q) (hq : q ≤ 1/10000) (ha : Fit q S A.site A.angle)
    (hy : Good 1 q S y) (hd : dist y A.site ≤ 1.3) :
    ∃ B : Patch, B.site = y ∧ Fit q S B.site B.angle ∧ Match q A B := by
  by_cases h : y = A.site
  · exact ⟨A, h.symm, ha, self_match h₀ _⟩
  have hn : near 1 A.site y := ⟨h, by rw [← dist_eq_norm]; linarith⟩
  obtain ⟨k,hk⟩ := ha.to_unit _ hy.1 hn
  obtain ⟨b,hb,he⟩ := anchor h₀ (by linarith) hy ha.good.1 (reverse_near hn) (k+3)
  rw [unit_neg, ← neg_sub y, map_neg, dist_neg_neg] at he
  refine ⟨⟨y, eu k + A.label, b⟩, rfl, hb, ?_, ?_⟩
  · exact angle_est h₀ (by rw [← dist_eq_norm]; exact site_sep (by linarith) ha.good hy.1 h)
      hk (he.trans (by linarith))
  · simpa using hk

lemma improve (h₀ : 0 ≤ q) (hq : q ≤ 1/10000)
    (ha : Fit q S A.site A.angle) (hb : Fit q S B.site B.angle)
    (hd : dist B.site A.site ≤ 1.3) (hdir : dist A.dir B.dir ≤ 0.1)
    (hval : dist (A.val B.site) (B.val B.site) ≤ 0.1) : Match q A B := by
  rw [at_site] at hval
  have near_gap (v : Plane) (hv : ‖v‖ ≤ 1.3) :
      dist (rotP A.angle v) (rotP B.angle v) ≤ 0.13 := by
    rw [rot_gap]
    exact (mul_le_mul hdir hv (norm_nonneg _) (by norm_num)).trans (by norm_num)
  by_cases h : B.site = A.site
  · have he : B.label-A.label = 0 := by
      apply lattice_sep
      rw [h, sub_self, map_zero, dist_comm] at hval
      rw [show T 0 = 0 from triPoint_zero 1]; linarith
    obtain ⟨y,hy,hn,hk⟩ := ha.from_unit 0
    obtain ⟨j,hj⟩ := hb.to_unit y hy (by rwa [h])
    rw [h] at hj
    have hu : eu 0 = eu j := by
      apply lattice_sep
      have hm := near_gap (y-A.site) (by linarith [hn.2])
      linarith [dist_triangle4_right (T (eu 0)) (T (eu j))
        (rotP A.angle (y-A.site)) (rotP B.angle (y-A.site)),
        dist_comm (T (eu 0)) (rotP A.angle (y-A.site)),
        dist_comm (T (eu j)) (rotP B.angle (y-A.site))]
    rw [← hu] at hj
    exact ⟨angle_est h₀ (by rw [← dist_eq_norm]; exact site_sep (by linarith) ha.good hy hn.1)
      hk hj, by rw [h, he, sub_self, map_zero, show T 0 = 0 from triPoint_zero 1, dist_self]; positivity⟩
  have hn : near 1 A.site B.site := ⟨h, by rw [← dist_eq_norm]; linarith⟩
  obtain ⟨k,hk⟩ := ha.to_unit _ hb.good.1 hn
  obtain ⟨j,hj⟩ := hb.to_unit _ ha.good.1 (reverse_near hn)
  have he : B.label-A.label = eu k := by
    apply lattice_sep
    linarith [dist_triangle_left (T (B.label-A.label)) (T (eu k)) (rotP A.angle (B.site-A.site))]
  have hj' : dist (rotP B.angle (B.site-A.site)) (T (eu (j+3))) ≤ 7*q := by
    rw [unit_neg, ← neg_sub A.site, map_neg, dist_neg_neg]; exact hj
  have hu : eu k = eu (j+3) := by
    apply lattice_sep
    have hm := near_gap (B.site-A.site) (by rw [← dist_eq_norm]; exact hd)
    linarith [dist_triangle4 (T (eu k)) (rotP A.angle (B.site-A.site))
      (rotP B.angle (B.site-A.site)) (T (eu (j+3))),
      dist_comm (T (eu k)) (rotP A.angle (B.site-A.site))]
  rw [← hu] at hj'
  exact ⟨angle_est h₀ (by rw [← dist_eq_norm]; exact site_sep (by linarith) ha.good hb.good.1 h)
    hk hj', by rwa [he]⟩

end Patch
end Orient.Rigid

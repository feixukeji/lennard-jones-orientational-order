import Orient.Rigid.Plane

open LJ LJ.Local Metric
noncomputable section
namespace Orient.Rigid

variable {q : ℝ} {S : Set Plane} {x y : Plane}

lemma reverse_near (h : near 1 x y) : near 1 y x :=
  ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩

lemma edge_err (hg : Good 1 q S x) (hy : y ∈ S) (h : near 1 x y) :
    |‖y-x‖^2 - 1| ≤ q := by
  obtain ⟨_, v, _, _, all, hv⟩ := hg
  obtain ⟨i, rfl⟩ := all y hy h
  simpa [err] using (hv i).1

lemma length_err {a : ℝ} (ha : 0 ≤ a) (h : |a^2 - 1| ≤ q) : |a-1| ≤ q := by
  have hq := (abs_nonneg _).trans h
  obtain ⟨l,r⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · by_cases h' : a ≤ 1
    · nlinarith
    · linarith
  · nlinarith [sq_nonneg (a-1)]

lemma site_sep (hq : q ≤ 1/100) (hg : Good 1 q S x) (hy : y ∈ S) (hne : y ≠ x) :
    0.99 ≤ dist y x := by
  rw [dist_eq_norm]
  by_cases h : ‖y-x‖ ≤ 13/10*1
  · linarith [(abs_le.mp (length_err (norm_nonneg _) (edge_err hg hy ⟨hne,h⟩))).1]
  · linarith

structure Fit (q : ℝ) (S : Set Plane) (x : Plane) (a : ℝ) : Prop where
  good : Good 1 q S x
  to_unit : ∀ y ∈ S, near 1 x y → ∃ k, dist (rotP a (y-x)) (T (eu k)) ≤ 7*q
  from_unit : ∀ k, ∃ y ∈ S, near 1 x y ∧ dist (rotP a (y-x)) (T (eu k)) ≤ 7*q

set_option maxHeartbeats 500000 in
lemma anchor (h₀ : 0 ≤ q) (hq : q ≤ 1/100) (hg : Good 1 q S x)
    (hy : y ∈ S) (h : near 1 x y) (k : Fin 6) :
    ∃ a, Fit q S x a ∧ dist (rotP a (y-x)) (T (eu k)) ≤ q := by
  obtain ⟨a,ha⟩ := turn_to (y-x) (T (eu k))
  rw [unit_norm] at ha
  have hy' := ha.le.trans (length_err (norm_nonneg _) (edge_err hg hy h))
  refine ⟨a, ?_, hy'⟩
  obtain ⟨v,_,mem,all,hv⟩ := hg.2
  obtain ⟨i,hi⟩ := all y hy h
  have step (j : Fin 6) : dist (v (j+1) - x) (rot6 (v j - x)) ≤ 6/5*q := by
    have h₁ (m) : |‖v m - x‖^2 - 1^2| ≤ q * 1^2 := by simpa [err] using (hv m).1
    have hs : |‖(v (j+1)-x) - (v j-x)‖^2 - 1^2| ≤ q * 1^2 := by
      rw [sub_sub_sub_cancel_right]
      simpa [err] using (hv j).2.1
    simpa [dist_eq_norm] using hex_step zero_lt_one h₀ (by linarith) (h₁ j) (h₁ (j+1))
      hs (hv j).2.2
  let d (m : Fin 6) := dist (rotP a (v (i+m)-x)) (T (eu (k+m)))
  have ds (m : Fin 6) : d (m+1) ≤ d m + 6/5*q := by
    unfold d
    rw [← add_assoc i, ← add_assoc k, unit_next]
    refine (dist_triangle _ (rotP a (rot6 (v (i+m)-x))) _).trans ?_
    rw [(rotP a).isometry.dist_eq, rotP_rot6, rot6.isometry.dist_eq]
    linarith [step (i+m)]
  have approx' (m : Fin 6) :
      dist (rotP a (v (i+m) - x)) (T (eu (k+m))) ≤ 7*q := by
    have hh : d 0 ≤ q := by simpa [d,hi] using hy'
    have h1 : d 1 ≤ d 0 + 6/5*q := ds 0
    have h2 : d 2 ≤ d 1 + 6/5*q := ds 1
    have h3 : d 3 ≤ d 2 + 6/5*q := ds 2
    have h4 : d 4 ≤ d 3 + 6/5*q := ds 3
    have h5 : d 5 ≤ d 4 + 6/5*q := ds 4
    change d m ≤ _
    fin_cases m <;> norm_num <;> linarith
  refine ⟨hg, ?_, ?_⟩
  · intro w hw hn
    obtain ⟨j, rfl⟩ := all w hw hn
    exact ⟨k+(j-i), by simpa using approx' (j-i)⟩
  · intro j
    exact ⟨_, (mem (i+(j-k))).1, (mem _).2, by simpa using approx' (j-k)⟩

lemma some_fit (h₀ : 0 ≤ q) (hq : q ≤ 1/100) (hg : Good 1 q S x) :
    ∃ a, Fit q S x a := by
  obtain ⟨v,_,mem,_⟩ := hg.2
  exact (anchor h₀ hq hg (mem 0).1 (mem 0).2 0).imp fun _ h => h.1

/-! The narrow annulus beyond the radius 0.62 is covered by the six
radius 0.61 discs around the regular spokes. -/
lemma annulus (w : Plane) (lo : 0.62 ≤ ‖w‖) (hi : ‖w‖ ≤ 0.63) :
    ∃ k, dist w (T (eu k)) ≤ 0.61 := by
  by_contra! h
  have dot (k : Fin 6) : inner ℝ w (T (eu k)) ≤ 0.515 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.61) (h k).le 2
    rw [dist_eq_norm, norm_sub_sq_real, unit_norm] at hs
    nlinarith
  have a := dot 0
  have b := dot 1
  have c := dot 2
  have d := dot 3
  have e := dot 4
  have f := dot 5
  norm_num [inner_coord, eu, T, triPoint] at a b c d e f
  have h₁ : |w 0| ≤ 0.515 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |Real.sqrt 3 * w 1| ≤ 1.03 - |w 0| := by
    rcases le_total 0 (w 0) with l|l
    · rw [abs_of_nonneg l, abs_le]; constructor <;> linarith
    · rw [abs_of_nonpos l, abs_le]; constructor <;> linarith
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg (w 0))
  rw [← pow_two, sq_abs] at h₄
  nlinarith [sq_abs (w 0), norm_sq_coord w]

lemma next_site {a : ℝ} (hq : q ≤ 1/1000) (hf : Fit q S x a) (p : Plane)
    (hp : dist p x ≤ 0.63) : ∃ y ∈ S, dist p y ≤ 0.62 := by
  by_cases h : dist p x ≤ 0.62
  · exact ⟨x, hf.good.1, h⟩
  have eq : ‖rotP a (p-x)‖ = dist p x := by rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
  obtain ⟨k,hk⟩ := annulus (rotP a (p-x)) (by linarith) (by linarith)
  obtain ⟨y,hy,_,hd⟩ := hf.from_unit k
  refine ⟨y,hy,?_⟩
  have := dist_triangle_right (rotP a (p-x)) (rotP a (y-x)) (T (eu k))
  rw [(rotP a).isometry.dist_eq, dist_sub_right] at this
  linarith

end Orient.Rigid

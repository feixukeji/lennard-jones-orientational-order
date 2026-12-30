import Orient.Evo.Period

/-! If all vertices lie in a ball, the winding test cannot accept an
exterior point. Use a common branch of the argument on a half-plane. -/
noncomputable section
open Set LJ LJ.Local
open scoped ComplexConjugate
namespace Orient.Evo
open Concrete

lemma mem_box {v : Lattice} {n : ℕ} : v ∈ Concrete.box n ↔ rad v ≤ n := by
  simp only [Concrete.box,Finset.mem_product,Finset.mem_Icc,rad]
  omega

lemma mem_boundary {v : Lattice} {n : ℕ} : v ∈ boundary n ↔ rad v = n := by
  rw [boundary,Finset.mem_filter,mem_box]
  exact and_iff_right_of_imp fun e => e.le

private def prev (v : Lattice) := (Concrete.next v.swap).swap

private lemma next_step {n : ℕ} (hn : 0 < n) (v : Lattice) (hv : v ∈ boundary n) :
    Concrete.next v ∈ boundary n ∧ prev (Concrete.next v) = v := by
  have a := mem_boundary.mp hv
  have b : rad (Concrete.next v) = n := by
    rw [Concrete.next,a]
    unfold rad at *
    split_ifs <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega
  refine ⟨mem_boundary.mpr b,?_⟩
  have e : rad (Concrete.next v).swap = n := by
    simpa only [rad,Prod.fst_swap,Prod.snd_swap,max_comm] using b
  rw [prev,Concrete.next,e,Concrete.next,a]
  unfold rad at a
  simp only [Prod.fst_swap,Prod.snd_swap]
  split_ifs <;> simp_all only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,Prod.fst_add,
    Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> omega

lemma next_sum {n : ℕ} (hn : 0 < n) (F : Lattice → ℝ) :
    ∑ i ∈ boundary n, F (Concrete.next i) = ∑ i ∈ boundary n, F i := by
  have inj : InjOn Concrete.next ↑(boundary n) := fun a ha b hb h =>
    (next_step hn a ha).2.symm.trans ((congrArg prev h).trans (next_step hn b hb).2)
  have e : (boundary n).image Concrete.next = boundary n :=
    Finset.eq_of_subset_of_card_le (by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (next_step hn _ ha).1) (Finset.card_image_of_injOn inj).ge
  exact (Finset.sum_image (f := F) inj).symm.trans (congrArg (fun s => ∑ i ∈ s, F i) e)

private def vec (x : Plane) : ℂ := ⟨x 0,x 1⟩

private lemma half_plane {x z a : Plane} (h : ‖a-z‖ < ‖x-z‖) :
    0 < (conj (vec (z-x)) * vec (a-x)).re := by
  have q := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : 2 ≠ 0)
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply,
    Real.norm_eq_abs,sq_abs] at q
  simp only [vec,Complex.mul_re,Complex.conj_re,Complex.conj_im,PiLp.sub_apply]
  nlinarith [sq_nonneg (a 0-x 0),sq_nonneg (a 1-x 1)]

private lemma difference (d a b : ℂ) (ha : 0 < (conj d*a).re) (hb : 0 < (conj d*b).re) :
    (conj a * b).arg = (conj d*b).arg - (conj d*a).arg := by
  let u := conj d*a
  let v := conj d*b
  have hu : u ≠ 0 := fun e => (show 0 < u.re from ha).ne' (by rw [e]; rfl)
  have hv : v ≠ 0 := fun e => (show 0 < v.re from hb).ne' (by rw [e]; rfl)
  have hd : d ≠ 0 := by rintro rfl; simp at ha
  have l := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have r := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have e : conj u*v = (Complex.normSq d:ℂ) * (conj a*b) := by
    unfold u v
    rw [map_mul,starRingEnd_self_apply,← Complex.mul_conj]
    ring
  have h : (conj u).arg = -u.arg := by
    rw [Complex.arg_conj,ite_eq_right (ne_of_lt (Complex.arg_lt_pi_iff.mpr (Or.inl ha.le)))]
  have m : (conj u).arg + v.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [h]
    unfold u v
    constructor <;> linarith
  rw [← Complex.arg_real_mul _ (Complex.normSq_pos.mpr hd),← e,
    Complex.arg_mul (by simpa using hu) hv m,h,neg_add_eq_sub]

lemma inside_bound {n : ℕ} (hn : 0 < n) {X : Patch} {x z : Plane} {R : ℝ}
    (h : ∀ i ∈ boundary n, ‖X i-z‖ ≤ R) (g : inside n X x) : ‖x-z‖ ≤ R := by
  by_contra! bad
  let F := fun i => (conj (vec (z-x))*vec (X i-x)).arg
  have e (i) (hi : i ∈ boundary n) :
      let a := X i-x
      let b := X (Concrete.next i)-x
      Complex.arg ⟨a 0*b 0+a 1*b 1,Local.cross a b⟩ = F (Concrete.next i)-F i := by
    have u := difference _ _ _ (half_plane ((h _ hi).trans_lt bad))
      (half_plane ((h _ (next_step hn _ hi).1).trans_lt bad))
    refine Eq.trans (congrArg Complex.arg ?_) u
    apply Complex.ext <;> simp [vec,Local.cross] <;> ring
  have w := g.2
  rw [Finset.sum_congr rfl e,Finset.sum_sub_distrib,next_sum hn F,sub_self] at w
  exact Real.pi_pos.not_gt w

end Orient.Evo

import Orient.Vib.Phonon

/-! Identification with the line derivatives and the periodic evaluation
used in the definition of `Concrete.pair` and `Concrete.smoothEnergy`. -/
noncomputable section
open LJ LJ.Low LJ.Exp Filter Topology Orient.Concrete
namespace Orient.Vib

private def force (p : ℝ) (z q : Plane) (x : ℝ) :=
  2*inner ℝ (z+x • q) q * (-p) * (‖z+x • q‖^2)^(-p-1)

private lemma line (z q : Plane) (x : ℝ) :
    HasDerivAt (fun t : ℝ => z+t • q) q x := by
  simpa using ((hasDerivAt_id' x).smul_const q).const_add z

private lemma force_deriv (p : ℝ) {z : Plane} (hz : z ≠ 0) (q : Plane) :
    HasDerivAt (force p z q) (bf (pH p z) q q) 0 := by
  have u := line z q 0
  have a := ((u.inner ℝ (hasDerivAt_const (0:ℝ) q)).const_mul 2).mul_const (-p)
  have b := u.norm_sq.rpow_const (p := -p-1) (Or.inl (by simp [hz]))
  have w := a.mul b
  simp only [zero_smul,add_zero,inner_zero_right,zero_add,real_inner_self_eq_norm_sq] at w
  convert w using 1
  · rfl
  have h : ‖z‖^2 ≠ 0 := by positivity
  rw [bf_pH, Real.rpow_sub_one h (-p-1),Real.rpow_sub_one h (-p)]
  ring

lemma pair_second (m n : ℝ) {z : Plane} (hz : z ≠ 0) (q : Plane) :
    deriv (deriv (fun t : ℝ => Gen.V m n ‖z+t • q‖)) 0 = bf (HV m n z) q q := by
  have w := (((force_deriv (m/2) hz q).const_mul n).sub
    ((force_deriv (n/2) hz q).const_mul m)).div_const (m-n)
  rw [bf_HV]
  apply HasDerivAt.deriv
  apply w.congr_of_eventuallyEq
  have hv : ∀ᶠ x : ℝ in 𝓝 0, z+x • q ≠ 0 :=
    (line z q 0).continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hz))
  filter_upwards [eventually_eventually_nhds.mpr hv] with x hx
  have p (k : ℝ) :
      HasDerivAt (fun t : ℝ => (‖z+t • q‖^2)^(-k)) (force k z q x) x :=
    (line z q x).norm_sq.rpow_const (Or.inl (by have := hx.self_of_nhds; positivity))
  apply HasDerivAt.deriv
  refine ((((p (m/2)).const_mul n).sub ((p (n/2)).const_mul m)).div_const
    (m-n)).congr_of_eventuallyEq ?_
  exact hx.mono fun t ht => V_pow ht m n

def plane (u : Lattice → Plane) (hu : Function.HasFiniteSupport u) : Crystal Lattice :=
  ⟨Equiv.addRight,fun v w i => (add_assoc i v w).symm,fun i => add_zero i,u,hu⟩

variable {M : ℕ}
private def idx (h : 0 < M) (x : ℤ) : Fin M :=
  ⟨(x % M).toNat,(Int.toNat_lt_of_ne_zero h.ne').mpr (Int.emod_lt_of_pos _ (by omega))⟩
private def move (h : 0 < M) (v : Lattice) (i : Fin M × Fin M) :=
  (idx h (i.1.val+v.1),idx h (i.2.val+v.2))

private lemma move_add (h : 0 < M) (v w : Lattice) (i : Fin M × Fin M) :
    move h (v+w) i = move h w (move h v i) := by
  have a (x y : ℤ) : idx h (x+y) = idx h ((idx h x).val + y) := by
    apply Fin.ext
    simp only [idx,Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (M:ℤ) ≠ 0)),
      Int.emod_add_emod]
  simp only [move,Prod.fst_add,Prod.snd_add,← add_assoc]
  rw [← a,← a]

private lemma move_zero (h : 0 < M) (i : Fin M × Fin M) : move h 0 i = i := by
  have a (k : Fin M) : idx h k.val = k := by
    apply Fin.ext
    simp [idx,Int.emod_eq_of_lt (by omega : 0 ≤ (k.val:ℤ)) (by omega : (k.val:ℤ) < M)]
  simp [move,a]

def torus (h : 0 < M) (u : Field M) : Crystal (Fin M × Fin M) where
  tr v := ⟨move h v,move h (-v),
    fun i => by rw [← move_add,add_neg_cancel,move_zero],
    fun i => by rw [← move_add,neg_add_cancel,move_zero]⟩
  shift := move_add h
  zero := move_zero h
  u := u
  finite := Set.toFinite _

lemma diff_eq (h : 0 < M) (u : Field M) (v : Lattice) (i : Fin M × Fin M) :
    (torus h u).diff v i = periodic u i v - u i := by
  rw [periodic,dite_eq_left h]
  rfl

def torusForm (m n l s : ℝ) (u : Field M) :=
  ∑ i, (∑ v ∈ offsets s, deriv (deriv (fun t : ℝ =>
    Gen.V m n ‖triPoint l v+t • (periodic u i v-u i)‖)) 0)/2

lemma torusForm_eq (m n l s : ℝ) (hl : 0 < l) (h : 0 < M) (u : Field M) :
    torusForm m n l s u = (torus h u).quadratic m n l s := by
  rw [torusForm,← Finset.sum_div,Finset.sum_comm,Crystal.quadratic]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [Crystal.hessian,tsum_fintype]
  have hn := Low.triPoint_ne_zero hl ((offsets_iff _ _).mp hv).1
  simp only [diff_eq,pair_second m n hn]

theorem phonon_periodic {m n b : ℝ} (hn : 6 ≤ n) (hm : n < m) (hb : 1 ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Set.Icc 1 b, ∀ M : ℕ, 4 ≤ M →
      ∀ u : Field M,
      let G := orbit (fun v => ∑ i, ‖periodic u i v-u i‖^2) e
      let Q := torusForm m n (ell m n t) (M/4 : ℝ) u
      c*G ≤ Q ∧ Q ≤ C*G := by
  obtain ⟨c,C,hc,hC,w⟩ := phonon_uniform hn hm hb
  refine ⟨c,C,hc,hC,?_⟩
  intro t ht M hM u
  have h : 0 < M := by omega
  have a : 1 ≤ (M/4:ℝ) := by
    have : (4:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hl := ell_pos (by linarith : 2 < n) hm (zero_lt_one.trans_le ht.1)
  simpa only [Crystal.nearest,orbit,Crystal.grad,tsum_fintype,diff_eq,torusForm_eq _ _ _ _ hl h]
    using w t ht _ a (torus h u)

end Orient.Vib

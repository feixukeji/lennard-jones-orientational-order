import Orient.Evo.Low.Placement
import Orient.Rigid.Plane

/-! A single periodic displacement gives coordinates on the *whole* lifted
configuration. Bounds in these coordinates are independent of the pin. -/
noncomputable section
open LJ LJ.Local Set
open scoped Classical Fin.CommRing
namespace Orient.Evo.Low
open Concrete

variable {r : Run} {j : ℕ} {p : Period}

lemma tri_add (l : ℝ) (v w : Lattice) :
    triPoint l (v+w) = triPoint l v + triPoint l w := by
  rw [← sub_eq_iff_eq_add,triPoint_sub,add_sub_cancel_right]

lemma tri_diff (l h : ℝ) (v : Lattice) :
    triPoint l v - triPoint h v = (l-h) • Rigid.T v := by
  ext i
  fin_cases i <;> simp [Rigid.T,triPoint] <;> ring

variable [NeZero (r.a.M j)]

def net (r : Run) (j : ℕ) [NeZero (r.a.M j)] (p : Period) (u : Field (r.a.M j))
    (x : Plane) (v : Lattice) :=
  rotP p.angle (triPoint (r.spacing j) v +
    (Real.sqrt r.a.β)⁻¹ • (u (red (r.a.M j) v)+x))

lemma net_rep (u : Field (r.a.M j)) (x : Plane) (i : Index r j) :
    net r j p u x (repIdx i) = placeField r j p u x i := by
  rw [net,red_rep,map_add,map_smul]
  rfl

lemma net_shift (ref : r.reference j p) (u : Field (r.a.M j)) (x : Plane) (v w : Lattice) :
    net r j p u x (v+r.a.M j • w) = net r j p u x v + p.shift w := by
  rw [net,net,red_add,red_mul,add_zero,tri_add,add_right_comm,
    map_add _ (_ + _),shift_lattice ref]

lemma decompose {M : ℕ} [NeZero M] (v : Lattice) :
    ∃ w : Lattice, v = repIdx (red M v) + M • w := by
  have d (x : ℤ) : x = (((↑x:Fin M).val:ℕ):ℤ) + M • (x / M) := by
    rw [Fin.val_intCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne M)),
      nsmul_eq_mul,Int.emod_add_mul_ediv]
  exact ⟨(v.1/M,v.2/M),Prod.ext (d v.1) (d v.2)⟩

lemma support_net (ref : r.reference j p) (u : Field (r.a.M j)) (x : Plane) :
    Concrete.support p (physical p (placeField r j p u x)) = range (net r j p u x) := by
  let y := placeField r j p u x
  let X := physical p y
  have central (a : Plane) : a ∈ p.central (points X) ↔ ∃ i, p.wrap (y i) = a := by
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,_⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨i,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),rfl⟩,(p.wrap_spec _).1⟩
  ext z
  change z ∈ (p.lift (points X)).val ↔ _
  simp only [Period.lift,mem_iUnion,central,mem_range]
  constructor
  · rintro ⟨a,⟨i,rfl⟩,v,rfl⟩
    obtain ⟨w,hw⟩ := (p.wrap_spec (y i)).2
    refine ⟨repIdx i + r.a.M j • (v-w),?_⟩
    rw [net_shift ref,net_rep,p.shift_sub]
    change y i + _ = _
    conv_lhs => lhs; rw [hw]
    abel
  rintro ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := decompose (M := r.a.M j) v
  let i := red (r.a.M j) v
  obtain ⟨t,ht⟩ := (p.wrap_spec (y i)).2
  refine ⟨_,⟨i,rfl⟩,t+w,?_⟩
  conv_rhs => rw [hw,net_shift ref,net_rep]
  have add : p.shift (t+w) = p.shift t + p.shift w := by rw [Period.shift,tri_add,map_add]; rfl
  change _ = y i + p.shift w
  rw [add]
  conv_rhs => lhs; rw [ht]
  abel

def Close (X : Patch) (l θ τ : ℝ) :=
  ∀ v w, dist (X v-X w) (rotP θ (triPoint l (v-w))) ≤ (τ/100*l)*‖Rigid.T (v-w)‖

lemma net_close (β : 0 < r.a.β) (b : 0 < r.a.b) {l : ℝ}
    (h : 1620*r.a.b + |r.spacing j-l| ≤ r.a.τ/100*l)
    {u : Field (r.a.M j)} (edge : Edges u (810*(r.a.b * Real.sqrt r.a.β))) (x : Plane) :
    Close (net r j p u x) l p.angle r.a.τ := by
  intro v w
  let d := v-w
  have a := edge.delta w d
  rw [show w+d = v by unfold d; abel] at a
  have z := a.trans (mul_le_mul_of_nonneg_right (coords d) (by positivity))
  rw [dist_eq_norm,net,net,← map_sub,← map_sub,LinearIsometryEquiv.norm_map,
    add_sub_add_comm,add_sub_right_comm,triPoint_sub,tri_diff,← smul_sub,add_sub_add_right_eq_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,norm_smul,Real.norm_of_nonneg (by positivity)]
  have q : (Real.sqrt r.a.β)⁻¹ *
      ‖u (red (r.a.M j) v) - u (red (r.a.M j) w)‖ ≤ 1620*r.a.b * ‖Rigid.T d‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    unfold Rigid.T
    linarith
  exact (add_le_add le_rfl q).trans (by
    rw [← add_mul,add_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Orient.Evo.Low

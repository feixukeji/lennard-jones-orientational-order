import Orient.Swap.Convolution
import Orient.Swap.Polygon

/-! Nonzero terms of the retention average keep the whole inner disc,
in the chosen centred lift. -/
noncomputable section
open Set LJ LJ.Local Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {p : Period} {x y z : Plane}

private lemma coeff_floor {r t : ℝ} {k : ℤ} (h : |r| ≤ p.L/4)
    (e : r = t + p.L*k) : ⌊t/p.L + 1/2⌋ = -k := by
  obtain ⟨l,u⟩ := abs_le.mp h
  rw [Int.floor_eq_iff,Int.cast_neg]
  constructor
  · rw [← sub_le_iff_le_add,le_div_iff₀ p.pos]
    linarith [p.pos]
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ p.pos]
  linarith [p.pos]

lemma centered (v : Lattice) (near : ‖x+p.shift v-z‖ ≤ p.L/8) :
    liftAt p z x = x+p.shift v := by
  let d := (rotP p.angle).symm (x-z)
  let b := d + triPoint p.L v
  have small : ‖b‖ ≤ p.L/8 := by
    rw [add_sub_right_comm,Period.shift,← (rotP p.angle).symm.norm_map,map_add,
      LinearIsometryEquiv.symm_apply_apply] at near
    exact near
  have c (i : Fin 2) : |b i| ≤ p.L/8 := (PiLp.norm_apply_le b i).trans small
  have root : 1 ≤ Real.sqrt 3 := by norm_num
  have hroot : 0 < Real.sqrt 3 := by positivity
  have c₁ : |b 1 / Real.sqrt 3| ≤ p.L/8 := by
    rw [abs_div,abs_of_pos hroot]
    exact (div_le_self (abs_nonneg _) root).trans (c 1)
  have a : ⌊(d 0 - d 1/Real.sqrt 3)/p.L + 1/2⌋ = -v.1 := by
    refine coeff_floor (p := p) (r := b 0-b 1/Real.sqrt 3) ?_ ?_
    · exact (abs_sub _ _).trans (by linarith [c 0])
    simp [b,triPoint]
    field_simp
    ring
  have g : ⌊2*d 1/Real.sqrt 3/p.L + 1/2⌋ = -v.2 := by
    refine coeff_floor (p := p) (r := 2*b 1/Real.sqrt 3) ?_ ?_
    · rw [mul_div_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    simp [b,triPoint]
    field_simp
  change x - p.shift (⌊(d 0-d 1/Real.sqrt 3)/p.L+1/2⌋,⌊2*d 1/Real.sqrt 3/p.L+1/2⌋) = _
  rw [a,g,show (-v.1,-v.2) = -v from rfl,shift_neg,sub_neg_eq_add]

lemma removed_far {K R : ℝ} (hk : 1 ≤ K) (hr : 0 < R) (hl : 48*K*R ≤ p.L)
    (h : ‖liftAt p z x-z‖ ≤ 2*K*R) (hy : 3*K*R ≤ ‖liftAt p z y-z‖) :
    R ≤ sepDist p y x := by
  have d : ∃ u, liftAt p z x = x - p.shift u := ⟨_,rfl⟩
  obtain ⟨u,e⟩ := d
  refine le_ciInf fun v => ?_
  by_contra! bad
  have eq : y+p.shift (v-u)-z = (y-x+p.shift v)+(liftAt p z x-z) := by
    rw [shift_sub,e]; abel
  have w := norm_add_le (y-x+p.shift v) (liftAt p z x-z)
  rw [← eq] at w
  have s := mul_le_mul_of_nonneg_right hk hr.le
  have t := centered (p := p) (x := y) (z := z) (v-u) (by linarith)
  rw [t] at hy
  linarith

def chance {ι : Type} (I : Finset ι) (p : ι → ℝ) (B : Finset ι) :=
  ∏ i ∈ I, if i ∈ B then p i else 1-p i

lemma average_error {ι : Type} {I : Finset ι} {p : ι → ℝ} {f : Finset ι → ℝ}
    {c K : ℝ} (hp : ∀ i, p i ∈ Icc (0:ℝ) 1) (hk : 0 ≤ K)
    (h : ∀ B ⊆ I, chance I p B ≠ 0 → |c - f B| ≤ K) :
    |c - average I p f| ≤ K := by
  have eq : ∑ B ∈ I.powerset, chance I p B = 1 := by
    have e := Finset.prod_add p (fun i => 1-p i) I
    simp only [add_sub_cancel,Finset.prod_const_one] at e
    refine Eq.trans (Finset.sum_congr rfl fun B hB => ?_) e.symm
    unfold chance
    rw [← Finset.prod_sdiff (Finset.mem_powerset.mp hB),mul_comm]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i hi => ite_eq_left hi)
      (Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_sdiff.mp hi).2)
  let g := fun B => if chance I p B = 0 then 0 else c - f B
  have e : c - average I p f = average I p g := by
    have s : c = ∑ B ∈ I.powerset, chance I p B*c := by rw [← Finset.sum_mul,eq,one_mul]
    conv_lhs => lhs; rw [s]
    unfold average
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    change chance I p B*c - chance I p B*f B = chance I p B*g B
    by_cases b : chance I p B = 0
    · simp [b]
    simp [g,b,mul_sub]
  rw [e]
  refine average_bound hp fun B hB => ?_
  unfold g
  split
  · rwa [abs_zero]
  exact h _ hB (by assumption)

lemma retention {K R : ℝ} (hk : 1 ≤ K) (hr : 0 < R) {C B : Cloud}
    (sub : B ⊆ up p z C)
    (h : chance (up p z C) (fun x => cap (3*K*R) ‖x.1-z‖) B ≠ 0) :
    ∃ T ⊆ C, up p z T = B ∧
      (∀ x ∈ B, ‖x.1-z‖ ≤ 6*K*R) ∧
      ∀ x ∈ C \ T, 3*K*R ≤ ‖liftAt p z x.1-z‖ := by
  let f := fun x : Plane × Bits => (liftAt p z x.1,x.2)
  have pos : 0 < 3*K*R := by
    have k : 0 < K := zero_lt_one.trans_le hk
    positivity
  let T := C.filter (fun x => f x ∈ B)
  have eq : up p z T = B := by
    have e : up p z T = (up p z C).filter (· ∈ B) := by
      unfold up
      rw [Finset.filter_image]
    rw [e]
    ext x
    simp only [Finset.mem_filter]
    exact ⟨And.right,fun hx => ⟨sub hx,hx⟩⟩
  refine ⟨T,Finset.filter_subset _ _,eq,?_,?_⟩
  · intro x hx
    have n := Finset.prod_ne_zero_iff.mp h x (sub hx)
    rw [ite_eq_left hx] at n
    exact (cap_support pos n).trans_eq (by ring)
  intro x hx
  obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hx
  have b : f x ∉ B := fun e => out (Finset.mem_filter.mpr ⟨mem,e⟩)
  have n := Finset.prod_ne_zero_iff.mp h (f x) (Finset.mem_image.mpr ⟨_,mem,rfl⟩)
  rw [ite_eq_right b] at n
  by_contra! bad
  change ‖(f x).1-z‖ < 3*K*R at bad
  have o : cap (3*K*R) ‖(f x).1-z‖ = 1 :=
    step_one ((one_le_div (by linarith : 0 < 2*(3*K*R)-3*K*R)).mpr (by linarith))
  exact n (sub_eq_zero.mpr o.symm)

end Orient.Swap

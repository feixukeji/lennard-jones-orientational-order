import Orient.Swap.Volume

/-! Absolute convergence and tails of the image sums used in §6.
Separation is required on the whole torus, including periodic copies
of each point. -/
noncomputable section
open Set LJ LJ.Local
open scoped Classical
namespace Orient.Swap

variable {η R : ℝ} {p : Period} {X : Cloud}

def pairConst (w : Window) (η : ℝ) :=
  (w.n*η^(6-w.m) + w.m*η^(6-w.n))/(w.m-w.n)

lemma pairConst_pos (w : Window) (hη : 0 < η) : 0 < pairConst w η := by
  have n : 0 < w.n := by linarith [w.hn]
  have m := n.trans w.hm
  have d := sub_pos.mpr w.hm
  unfold pairConst
  positivity

lemma V_zero (w : Window) : Gen.V w.m w.n 0 = 0 := by
  simp [Gen.V,Real.zero_rpow (by linarith [w.hm,w.hn] : -w.m ≠ 0),
    Real.zero_rpow (by linarith [w.hn] : -w.n ≠ 0)]

lemma V_tail (w : Window) (hη : 0 < η) {r : ℝ} (hr : η ≤ r) :
    |Gen.V w.m w.n r| ≤ pairConst w η * (r^6)⁻¹ := by
  have n : 0 < w.n := by linarith [w.hn]
  have m := n.trans w.hm
  have d := sub_pos.mpr w.hm
  have pos := hη.trans_le hr
  have power (a : ℝ) (ha : 6 ≤ a) : r^(-a) ≤ η^(6-a)*(r^6)⁻¹ := by
    have hl := Real.rpow_le_rpow_of_nonpos hη hr (sub_nonpos.mpr ha)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl (by positivity))
    rw [← Real.rpow_natCast r 6,← Real.rpow_neg pos.le,← Real.rpow_add pos]
    congr 1
    push_cast
    ring
  unfold Gen.V pairConst
  rw [abs_div,abs_of_pos d,div_mul_eq_mul_div,add_mul,mul_assoc,mul_assoc w.m]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_)) d.le
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (power _ (w.hn.trans w.hm.le)) n.le
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (power _ w.hn) m.le

def pairTail (w : Window) (η R : ℝ) := pairConst w η * (2 / (η^2 * (R-η/2)^4))

lemma image_sum {ι : Type} (w : Window) (hη : 0 < η) (hr : η ≤ R)
    (Y : ι → Plane) (sep : ∀ i j, i ≠ j → η ≤ ‖Y i - Y j‖)
    (x : Plane) (f : ι → ℝ) (test : ∀ i, f i ≠ 0 →
      R ≤ ‖Y i - x‖ ∧ f i = Gen.V w.m w.n ‖Y i - x‖) :
    Summable f ∧ |∑' i, f i| ≤ pairTail w η R := by
  have b (S : Finset ι) : ∑ i ∈ S, ‖f i‖ ≤ pairTail w η R := by
    let T := S.filter (fun i => f i ≠ 0)
    have inT {i} (hi : i ∈ T) := test i (Finset.mem_filter.mp hi).2
    have eq : ∑ i ∈ S, ‖f i‖ = ∑ i ∈ T, ‖f i‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi he => ?_
      exact norm_eq_zero.mpr (by by_contra e; exact he (Finset.mem_filter.mpr ⟨hi,e⟩))
    have area := sum_inv_six_le hη hr T Y (fun i _ j _ => sep i j) x fun _ h => (inT h).1
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left area (pairConst_pos w hη).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Real.norm_eq_abs,(inT hi).2]
    exact V_tail w hη (hr.trans (inT hi).1)
  have sm := summable_of_sum_le (f := fun i => ‖f i‖) (fun _ => norm_nonneg _) b
  refine ⟨sm.of_norm,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm sm).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b)

lemma shift_large (p : Period) {v : Lattice} (hv : v ≠ 0) : p.L ≤ ‖p.shift v‖ := by
  rw [Period.shift,LinearIsometryEquiv.norm_map]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_triPoint_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_hexNat ⟨v,hv⟩)

lemma shift_neg (p : Period) (v : Lattice) : p.shift (-v) = -p.shift v := by
  simpa only [zero_sub,shift_zero] using shift_sub p 0 v

lemma shift_add (p : Period) (u v : Lattice) : p.shift (u+v) = p.shift u+p.shift v := by
  rw [← sub_neg_eq_add,shift_sub,shift_neg,sub_neg_eq_add]

def imagePos {X : Cloud} (p : Period) (i : X × Lattice) := i.1.val.1 + p.shift i.2

lemma image_sep (h : separated p η X) (hL : η ≤ p.L)
    (i k : X × Lattice) (ne : i ≠ k) : η ≤ ‖imagePos p i - imagePos p k‖ := by
  by_cases hi : i.1 = k.1
  · have v : i.2-k.2 ≠ 0 := sub_ne_zero.mpr (fun e => ne (Prod.ext hi e))
    rw [imagePos,imagePos,hi,add_sub_add_left_eq_sub,← shift_sub]
    exact hL.trans (shift_large p v)
  exact (lift_sep h i.1.property k.1.property (fun e => hi (Subtype.ext e)) _ _).le

def potential (w : Window) (p : Period) (x y : Plane) :=
  ∑' v : Lattice, Gen.V w.m w.n ‖y + p.shift v - x‖

lemma potential_sym (w : Window) (p : Period) (x y : Plane) :
    potential w p x y = potential w p y x := by
  unfold potential
  rw [← (Equiv.neg Lattice).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.neg_apply,shift_neg]
  rw [norm_sub_rev,show x-(y+-p.shift v) = x+p.shift v-y by abel]

lemma potential_shift (w : Window) (p : Period) (x y : Plane) (u v : Lattice) :
    potential w p (x-p.shift u) (y-p.shift v) = potential w p x y := by
  unfold potential
  rw [← (Equiv.addRight (u-v)).tsum_eq (fun i => Gen.V w.m w.n ‖y + p.shift i - x‖)]
  refine tsum_congr fun i => ?_
  rw [show Equiv.addRight (u-v) i = i+(u-v) from rfl,shift_add,shift_sub]
  rw [show y-p.shift v+p.shift i-(x-p.shift u) = y+(p.shift i+(p.shift u-p.shift v))-x by abel]

def row (w : Window) (p : Period) (x : Plane) (X : Cloud) :=
  ∑ y ∈ X, potential w p x y.1

lemma row_tsum (w : Window) (hη : 0 < η) (hs : separated p η X) (hL : η ≤ p.L)
    (x : X) :
    let f := fun i : X × Lattice => Gen.V w.m w.n ‖imagePos p i - x.val.1‖
    Summable f ∧ (∑' i, f i) = row w p x.val.1 X := by
  intro f
  have sm := (image_sum w hη le_rfl (imagePos p) (image_sep hs hL) x.val.1 f (by
    intro i hi
    have n : i ≠ (x,0) := by
      rintro rfl
      simp [f,imagePos,shift_zero,V_zero]
        at hi
    exact ⟨by simpa [imagePos,shift_zero] using image_sep hs hL i (x,0) n,rfl⟩)).1
  refine ⟨sm,?_⟩
  rw [sm.tsum_prod,tsum_fintype]
  exact X.sum_attach (fun y => potential w p x.val.1 y.1)

lemma period_energy (w : Window) (hη : 0 < η) (hs : separated p η X)
    (hL : η ≤ p.L) (hc : ∀ x ∈ X, x.1 ∈ p.domain) :
    p.energy w.m w.n (points X) = (1/2:ℝ) * ∑ x ∈ X, row w p x.1 X := by
  let Y := p.central (points X)
  let f (x : X) : Y := ⟨x.val.1,⟨x.val,x.property,rfl⟩,hc _ x.property⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      by_contra ne
      have d := (hs _ x.property _ y.property (fun e => ne (Subtype.ext e))).trans_le
        (sep_norm _ _ _)
      rw [show x.val.1 = y.val.1 from congrArg Subtype.val h,sub_self,norm_zero] at d
      exact hη.not_ge d.le
    intro y
    obtain ⟨x,hx,e⟩ := y.property.1
    exact ⟨⟨x,hx⟩,Subtype.ext e⟩
  let e := Equiv.ofBijective f bij
  unfold Period.energy
  congr 1
  rw [← e.tsum_eq,tsum_fintype,← X.sum_attach]
  refine Finset.sum_congr rfl fun x _ => ?_
  let g (i : Y × Lattice) := Gen.V w.m w.n ‖(e x).val-(i.1.val+p.shift i.2)‖
  have sub : Function.support g ⊆ {i | i ≠ (e x,0)} := by
    intro i hi eq
    simp [Function.mem_support,g,eq,shift_zero,V_zero] at hi
  refine (tsum_subtype_eq_of_support_subset sub).trans ?_
  rw [← (e.prodCongr (Equiv.refl Lattice)).tsum_eq]
  refine (tsum_congr ?_).trans (row_tsum w hη hs hL x).2
  intro i
  change Gen.V w.m w.n ‖x.val.1-imagePos p i‖ = _
  rw [norm_sub_rev]

end Orient.Swap

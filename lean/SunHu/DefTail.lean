import SunHu.DefPotential

/-! Uniform control of the field of a separated periodic crystal away
from all its lifted particles, by summing dyadic shell estimates. -/
open LJ LJ.Low Real MeasureTheory Finset
open scoped Classical
noncomputable section
namespace SunHu.Defect.Kernel

variable {p : Powers} {r R : ℝ} {ι : Type}

def Separated (x : ι → Plane) (r : ℝ) :=
  ∀ i j, i ≠ j → r < dist (x i) (x j)

theorem Separated.count {x : ι → Plane} (s : Separated x r) (rp : 0 < r)
    (sm : r ≤ 1) (hr : 1 ≤ R) (z : Plane)
    (S : Finset ι) (h : ∀ i ∈ S, dist (x i) z ≤ 2*R) :
    (S.card:ℝ) ≤ (5*R/r)^2 := by
  have inj : Function.Injective x := fun i j eq => by
    by_contra ne
    have k := s _ _ ne
    rw [eq,dist_self] at k
    exact (lt_irrefl _ (rp.trans k))
  have sparse : Nets.Sparse (S.image x) r := by
    intro a ha b hb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact s _ _ (fun q => e (by rw [q]))
  have t (w) (hw : w ∈ S.image x) : dist w z ≤ 2*R := by
    obtain ⟨i,l,rfl⟩ := mem_image.mp hw
    exact h _ l
  have k := planar.packing rp sparse (by linarith) z t
  rw [card_image_of_injective _ inj] at k
  apply k.trans
  exact pow_le_pow_left₀ (div_nonneg (by linarith) rp.le)
    (div_le_div_of_nonneg_right (by linarith) rp.le) _

theorem Minor.far_pt (u : Minor p) (hr : 1 ≤ R) {a z : Plane}
    (h : R ≤ dist a z) : |u.H (a-z)| ≤ u.C/R^4 := by
  have l := zero_lt_one.trans_le hr
  rw [dist_eq_norm] at h
  apply (u.decay _).trans
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ u.pos.le
  have e : dcy p.m (a-z) ≤ R^(-p.m) :=
    rpow_le_rpow_of_nonpos l (by linarith) (neg_nonpos.mpr p.m_pos.le)
  apply e.trans
  have t := rpow_le_rpow_of_exponent_le hr
    (show -p.m ≤ -↑(4:ℕ) by push_cast;linarith [p.hm,p.hn])
  rw [Real.rpow_neg l.le (↑(4:ℕ)),rpow_natCast] at t
  exact t

theorem Minor.shell (u : Minor p) {x : ι → Plane} (s : Separated x r)
    (rp : 0 < r) (sm : r ≤ 1) (hr : 1 ≤ R) (z : Plane) (S : Finset ι)
    (h : ∀ i ∈ S, R ≤ dist (x i) z ∧ dist (x i) z ≤ 2*R) :
    (∑ i ∈ S, |u.H (x i-z)|) ≤ 25*u.C/(r^2*R^2) := by
  have p := u.pos
  have t := zero_lt_one.trans_le hr
  apply (sum_le_sum (fun i a => u.far_pt hr (h i a).1)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (s.count rp sm hr z S (fun i b => (h i b).2))
    (show 0 ≤ u.C/R^4 by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem Minor.far (u : Minor p) {x : ι → Plane} (s : Separated x r)
    (rp : 0 < r) (sm : r ≤ 1) (hr : 1 ≤ R) (z : Plane)
    (h : ∀ i, R ≤ dist (x i) z) :
    Summable (fun i => u.H (x i-z)) ∧
      |∑' i, u.H (x i-z)| ≤ 50*u.C/(r^2*R^2) := by
  have t := zero_lt_one.trans_le hr
  have choose_level (i : ι) : ∃ a : ℕ, 2^a*R ≤ dist (x i) z ∧ dist (x i) z < 2^(a+1)*R := by
    obtain ⟨a,l,w⟩ := exists_nat_pow_near ((one_le_div t).mpr (h i)) (by norm_num : (1:ℝ)<2)
    exact ⟨a,(le_div_iff₀ t).mp l,(div_lt_iff₀ t).mp w⟩
  choose e h₁ h₂ using choose_level
  have f (S : Finset ι) : ∑ i ∈ S, |u.H (x i-z)| ≤ 50*u.C/(r^2*R^2) := by
    obtain ⟨n,k⟩ := exists_nat_subset_range (S.image e)
    have step (i : ℕ) (_ : i ∈ range n) :
        (∑ j ∈ S with e j = i, |u.H (x j-z)|) ≤
          25*u.C/(r^2*R^2)*(1/4)^i := by
      apply (u.shell s rp sm (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (n:=i) (by norm_num : (1:ℝ) ≤ 2)) hr) z _ ?_).trans
      · rw [mul_pow,←pow_mul,Nat.mul_comm i,pow_mul,one_div,inv_pow]
        norm_num
        exact le_of_eq (by field_simp)
      · intro j a
        have w := h₂ j
        rw [←(mem_filter.mp a).2]
        rw [pow_succ'] at w
        exact ⟨h₁ _,by linarith⟩
    rw [←sum_fiberwise_of_maps_to (s:=S) (g:=e) (t:=range n)
      (fun i a => k (mem_image_of_mem _ a))]
    apply (sum_le_sum step).trans
    rw [←mul_sum]
    have l : (∑ i ∈ range n, (1/4:ℝ)^i) ≤ 2 := by
      linarith [geom_sum_mul_neg (1/4:ℝ) n,show 0 ≤ (1/4:ℝ)^n by positivity]
    have a := u.pos
    apply (mul_le_mul_of_nonneg_left l (show 0 ≤ 25*u.C/(r^2*R^2) by positivity)).trans
    exact le_of_eq (by ring)
  have a := summable_of_sum_le (f:=fun i => |u.H (x i-z)|) (fun _ => abs_nonneg _) f
  exact ⟨a.of_abs,(norm_tsum_le_tsum_norm a.of_abs.norm).trans (a.tsum_le_of_sum_le f)⟩

end SunHu.Defect.Kernel

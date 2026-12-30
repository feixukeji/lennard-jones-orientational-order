import SunHu.DefReplication

/-! The actual star and error term of a configuration in the periodic
lift. Relative squared lengths are measured at reference spacing a,
which leaves them unchanged under compression. -/
open LJ LJ.Low Finset Filter Topology Real
open scoped Classical
noncomputable section
namespace SunHu.Defect.Hex
open Kernel (Index)

variable {p : Powers} {ι : Type} {M r θ : ℝ} {x : ι → Plane}

def test (p : Powers) (M : ℝ) (x : ι → Plane) (i : ι) (q : ℝ) :=
  HexS p.a q (lattice p M x) (p.a • x i)

def error (p : Powers) (M : ℝ) (x : ι → Plane) (i : ι) :=
  sInf {q : ℝ | 0 ≤ q ∧ test p M x i q}

def charge (p : Powers) (M θ : ℝ) (x : ι → Plane) (i : ι) :=
  if test p M x i θ then (error p M x i)^2 else 1

theorem monotone {i : ι} {u v : ℝ} (h : test p M x i u) (t : u ≤ v) : test p M x i v := by
  obtain ⟨f,a,b,c,d,e⟩ := h
  have k := mul_le_mul_of_nonneg_right t (sq_nonneg p.a)
  exact ⟨f,a,b,fun j => (c j).trans k,fun j => (d j).trans k,e⟩

theorem error_bound {i : ι} (a : 0 ≤ θ) (h : test p M x i θ) :
    0 ≤ error p M x i ∧ error p M x i ≤ θ := by
  let S := {q : ℝ | 0 ≤ q ∧ test p M x i q}
  have t : θ ∈ S := ⟨a,h⟩
  have l : 0 ∈ lowerBounds S := fun _ hz => hz.1
  exact ⟨le_csInf ⟨_,t⟩ l,csInf_le ⟨_,l⟩ t⟩

theorem charge_le (p : Powers) (M : ℝ) (x : ι → Plane) (i : ι)
    (a : 0 ≤ θ) (b : θ ≤ 1) : charge p M θ x i ≤ 1 := by
  rw [charge]
  split
  next h =>
    have k := error_bound a h
    exact pow_le_one₀ k.1 (k.2.trans b)
  next => exact le_rfl

theorem controlled (a : 0 ≤ θ) (b : θ ≤ 1) {i : ι} {q : ℝ} (u : 0 ≤ q)
    (h : test p M x i q) : θ^2*charge p M θ x i ≤ q^2 := by
  rw [charge]
  split
  · have t := error_bound u h
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ a b)).trans
      (pow_le_pow_left₀ t.1 t.2 _)
  next k =>
    rw [mul_one]
    exact pow_le_pow_left₀ a (not_lt.mp (fun v => k (monotone h v.le))) _

variable [Fintype ι]

def failed (p : Powers) (M θ : ℝ) (x : ι → Plane) :=
  univ.filter (fun i => ¬test p M x i θ)

theorem count (p : Powers) (M θ : ℝ) (x : ι → Plane) :
    (∑ i, charge p M θ x i) = (∑ i ∈ (failed p M θ x)ᶜ, (error p M x i)^2) +
      (failed p M θ x).card := by
  have t : (failed p M θ x)ᶜ = univ.filter (fun i => test p M x i θ) := by
    ext i
    simp [failed]
  rw [t,failed,←sum_filter_add_sum_filter_not (s:=univ) (p:=fun i => test p M x i θ)
    (f:=charge p M θ x)]
  congr 1
  · exact sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).2
  · rw [sum_congr (s₁:=univ.filter (fun i => ¬test p M x i θ)) (f:=charge p M θ x) rfl (g:=fun _ => (1:ℝ)) (fun i hi => ite_eq_right
      (mem_filter.mp hi).2),sum_const,nsmul_eq_mul,mul_one]


variable (A : Thermal.Pairs p)
theorem replica (b : θ ≤ 1) (a : 0 < θ) (rp : 0 < r)
    (sp : Kernel.Separated (Kernel.lift M x) r) {T : Finset Index} (cover : Contains p M x T)
    (n : ℕ) :
    constant A θ r*(∑ i, charge p M θ x i)*(interior T n).card ≤
      Kernel.blockEnergy p 1 M x n - p.e*(Fintype.card ι:ℝ)*n^2 := by
  let I := (univ : Finset ι) ×ˢ interior T n
  have t : ∀ z ∈ I, rescale p M x z ∈ array p M x n := by
    intro z hz
    exact present.mpr ⟨z.1,z.2,(mem_filter.mp (mem_product.mp hz).2).1,rfl⟩
  have e (z) (hz : z ∈ I) (q : ℝ) (qp : 0 ≤ q)
      (ok : HexS p.a q (array p M x n) (rescale p M x z)) :
      θ^2*charge p M θ x z.1 ≤ q^2 :=
    controlled a.le b qp (transfer cover (mem_product.mp hz).2 z.1 ok)
  have h := finite_bound A b a rp (sparse p sp n) I (rescale p M x)
    (fun z => charge p M θ x z.1) (injection p rp sp).injOn t
    (fun v _ => charge_le p M x v.1 a.le b) e
  unfold I at h
  rw [array_energy p rp sp n,sum_product] at h
  simp only [sum_const,nsmul_eq_mul,←mul_sum] at h
  linarith

theorem periodic (b : θ ≤ 1) (a : 0 < θ) (rp : 0 < r) (mp : 0 < M)
    (sp : Kernel.Separated (Kernel.lift M x) r) :
    constant A θ r*(∑ i, charge p M θ x i) ≤
      Kernel.energy p M p.a x-p.e*(Fintype.card ι:ℝ) := by
  obtain ⟨T,h⟩ := offset_finite p mp x
  have e := (density T).const_mul (constant A θ r*(∑ i, charge p M θ x i))
  have k := (Kernel.period_limit p one_pos mp sp rp).sub_const (p.e*(Fintype.card ι:ℝ))
  have u : p.ell 1 = p.a := by simp [Powers.ell]
  rw [mul_one] at e
  rw [u] at k
  apply le_of_tendsto_of_tendsto e k
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n w
  have z : 0 < (n:ℝ) := by exact_mod_cast w
  have m := replica A b a rp sp (T:=T) h n
  rw [←mul_div_assoc]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^2)
  rw [div_mul_cancel₀ _ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  exact m

theorem compressed (u : Kernel.Minor p) (b : θ ≤ 1) (a : 0 < θ)
    (rp : 0 < r) (mp : 0 < M) (sp : Kernel.Separated (Kernel.lift M x) r)
    {t : ℝ} (h : 1 < t) :
    constant A θ r*((∑ i ∈ (failed p M θ x)ᶜ,(error p M x i)^2)+
      (failed p M θ x).card) ≤ Kernel.excess p t M x := by
  rw [←count]
  exact (periodic A b a rp mp sp).trans (u.excess_ge A mp rp sp h)

end SunHu.Defect.Hex

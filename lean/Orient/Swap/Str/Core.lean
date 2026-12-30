import Orient.Swap.Cover

/-! A local description, with colours, valid for both the old prescribed
and the old periodic sewings. The supplied labels are kept out of the
central disc even after adding an arbitrary period vector. -/
noncomputable section
open LJ Set Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

variable {a : Params} {j : ℕ} {l : ℝ} {p q : Period} {ν : Channel}
  {A D X : Cloud} {u : Patch} {t : Bool} {x y z : Plane}

lemma tri_bounds (hl : 0 < l) (v : Lattice) :
    l*rad v/2 ≤ ‖triPoint l v‖ ∧ ‖triPoint l v‖ ≤ 7/4*l*rad v := by
  have h : (rad v:ℝ) = max |(v.1:ℝ)| |(v.2:ℝ)| := by
    simp [rad,Nat.cast_max]
  have a : (rad v:ℝ)^2 = (v.1:ℝ)^2 ∨ (rad v:ℝ)^2 = (v.2:ℝ)^2 := by
    rw [h]; rcases le_total |(v.1:ℝ)| |(v.2:ℝ)| with e|e
    · exact .inr (by rw [max_eq_right e,sq_abs])
    exact .inl (by rw [max_eq_left e,sq_abs])
  have b := pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans h.ge) 2
  have c := pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans h.ge) 2
  rw [sq_abs] at b c
  let m : ℝ := OAI.SharpPlanar.hexNat v
  have sm : (rad v:ℝ)^2/4 ≤ m := by
    refine le_trans ?_ (hexNat_ge_half v)
    rcases a with e|e <;> rw [e] <;> nlinarith
  have bg : m ≤ (7/4:ℝ)^2*(rad v:ℝ)^2 := by
    rw [show m = _ from hexNat_cast v]
    nlinarith [sq_nonneg ((v.1:ℝ)-v.2)]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_triPoint_sq]
    linarith only [mul_le_mul_of_nonneg_left sm (sq_nonneg l)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_triPoint_sq]
  linarith only [mul_le_mul_of_nonneg_left bg (sq_nonneg l)]

structure Scale (a : Params) (j : ℕ) (l : ℝ) : Prop where
  beta : 0 < a.β
  spacing : 0 < l
  large : 64 ≤ a.R j
  close : a.C*(a.R j:ℝ)^(1/8:ℝ) ≤ l*a.R j/16
  centre : a.cz ∈ Ioc 0 (l/32)
  tau : a.τ ∈ Ioc 0 (1/100)

def radius (l : ℝ) (R : ℕ) := l*R/4

lemma physical_close (s : Scale a j l) (sew : sewing a j l p ν true t X u D)
    {v : Lattice} (hv : v ∈ supplied (a.R j) true t) :
    ‖physical a j l p ν u v - motion (a.R j) l p ν v‖ ≤ l*a.R j/16 := by
  have h := sew.2.2.2.2.2.1 _ hv
  have b := Real.sqrt_pos.mpr s.beta
  refine le_trans ?_ s.close
  rw [physical,add_sub_cancel_left,norm_smul,LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (inv_pos.mpr b).le,inv_mul_le_iff₀ b]
  exact h.trans_eq (by ring)

lemma rad_sewn (s : Scale a j l) (sew : sewing a j l p ν true t X u D)
    {v : Lattice} (hv : v ∈ supplied (a.R j) true t) :
    radius l (a.R j) < ‖physical a j l p ν u v - centre (a.R j) p ν‖ ∧
    ‖physical a j l p ν u v - centre (a.R j) p ν‖ ≤ 88*(l*a.R j) := by
  have hr : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr (by have := s.large; omega)
  have r := physical_close s sew hv
  have e := abs_norm_sub_norm_le (physical a j l p ν u v - centre (a.R j) p ν)
    (motion (a.R j) l p ν v - centre (a.R j) p ν)
  rw [sub_sub_sub_cancel_right] at e
  have b := abs_le.mp (e.trans r)
  rw [motion,add_sub_cancel_left,LinearIsometryEquiv.norm_map] at b
  have a₀ : a.R j ≤ rad v ∧ rad v ≤ 50*a.R j := by
    simp only [supplied,Concrete.square,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
      Bool.true_eq_false,false_or,rad] at hv ⊢
    omega
  obtain ⟨lo,hi⟩ := tri_bounds s.spacing v
  have d := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr a₀.1) s.spacing.le
  have f := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr a₀.2) s.spacing.le
  push_cast at f
  unfold radius
  constructor <;> linarith [mul_pos s.spacing hr]

lemma core_radius (s : Scale a j l) (sew : sewing a j l p ν true t X u D)
    {b : Plane × Bits} (hb : b ∈ D) :
    ‖b.1-centre (a.R j) p ν‖ ≤ 88*(l*a.R j) := by
  have r := s.large
  refine inside_radius (by omega) (sew.2.2.1 _ hb) fun v hv => (rad_sewn s sew ?_).2
  have e := boundary_iff.mp hv
  simp only [supplied,Concrete.square,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,
    Bool.true_eq_false,false_or,rad] at e ⊢
  exact ⟨by omega,by omega,Or.inr (by omega)⟩

def transfer (p : Period) (b : Plane × Bits) : Plane × Bits := (p.wrap b.1,b.2)

lemma no_shift {L : ℝ} (hL : 0 < L) (large : 100*L ≤ q.L) (hx : ‖x-z‖ ≤ L/4)
    (hy : ‖y-z‖ ≤ 88*L) {v : Lattice} (e : x = y+q.shift v) : x = y := by
  have d : ‖q.shift v‖ ≤ L/4 + 88*L := by
    rw [← add_sub_cancel_left y (q.shift v),← e]
    exact (norm_sub_le_norm_sub_add_norm_sub x z y).trans (add_le_add hx (by rwa [norm_sub_rev]))
  by_cases h : v = 0
  · rwa [h,shift_zero,add_zero] at e
  linarith [shift_large q h]

lemma central_core (s : Scale a j l)
    (sew : sewing a j l p ν true t X u D)
    (eq : (if t then torus a j l p ν else p) = q)
    (large : 100*(l*a.R j) ≤ q.L)
    (hx : ‖x-centre (a.R j) p ν‖ ≤ radius l (a.R j))
    {b : Plane × Bits} (hb : b ∈ X) {v : Lattice} (e : x = b.1+q.shift v) :
    (x,b.2) ∈ D := by
  have pos : 0 < (a.R j:ℝ) := Nat.cast_pos.mpr (by have := s.large; omega)
  have same (y : Plane) (he : b.1 = q.wrap y)
      (h : ‖y-centre (a.R j) p ν‖ ≤ 88*(l*a.R j)) : x = y := by
    obtain ⟨w,hw⟩ := wrap_lift q y
    refine no_shift (mul_pos s.spacing pos) large hx h (v := v-w) ?_
    rw [e,he,shift_sub]
    exact Eq.trans (by abel) (congrArg (fun a => a+(q.shift v-q.shift w)) hw).symm
  have h := sew.2.2.2.1
  rw [eq] at h
  rw [h] at hb
  rcases Finset.mem_union.mp hb with hb|hb
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨lo,hi'⟩ := rad_sewn s sew hi
    exact (lo.not_ge ((same _ rfl hi') ▸ hx)).elim
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  rw [same _ rfl (core_radius s sew hy)]
  exact hy

lemma support_iff : x ∈ support p X ↔ ∃ b ∈ X, b.1 ∈ p.domain ∧
    ∃ v, x = b.1 + p.shift v := by
  constructor
  · intro h
    obtain ⟨_,⟨⟨b,hb,rfl⟩,hd⟩,v,rfl⟩ := mem_iUnion₂.mp h
    exact ⟨b,hb,hd,v,add_comm _ _⟩
  rintro ⟨b,hb,hd,v,rfl⟩
  exact mem_iUnion₂.mpr ⟨_,⟨⟨b,hb,rfl⟩,hd⟩,v,add_comm _ _⟩

lemma core_mem (sew : sewing a j l p ν true t X u D)
    (eq : (if t then torus a j l p ν else p) = q) {b : Plane × Bits} (hb : b ∈ D) :
    transfer q b ∈ X := by
  have h := sew.2.2.2.1
  rw [eq] at h
  rw [h]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩)

lemma core_support (sew : sewing a j l p ν true t X u D)
    (eq : (if t then torus a j l p ν else p) = q)
    (dom : ∀ b ∈ X, b.1 ∈ q.domain) {b : Plane × Bits} (hb : b ∈ D) :
    b.1 ∈ support q X :=
  let h := core_mem sew eq hb
  support_iff.mpr ⟨_,h,dom _ h,wrap_lift q b.1⟩

end Orient.Swap.Str

import Orient.Rec.Decode

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Concrete.Code

variable {p : Period} {x : Plane} {Q : Cell}

def addr (p : Period) (x : Plane) (i : ℕ) : Cell :=
  (i,⌊2^i*(p.u x/p.L)⌋₊,⌊2^i*(p.v x/p.L)⌋₊)

lemma addr_idx (hx : x ∈ p.domain) (i : ℕ) :
    Record.cellIndex p (2^i) x = (((addr p x i).2.1:ℤ),((addr p x i).2.2:ℤ)) := by
  obtain ⟨hu,hv⟩ := (p.mem_iff _).mp hx
  change (⌊((2^i:ℕ):ℝ)*p.u x/p.L⌋,⌊((2^i:ℕ):ℝ)*p.v x/p.L⌋) = _
  simp only [addr,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc,← Int.floor_toNat,
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by positivity : (0:ℝ) ≤ 2^i) hu.1)),
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (by positivity : (0:ℝ) ≤ 2^i) hv.1))]

lemma addr_parent (hx : x ∈ p.domain) {i l : ℕ} (h : i < l) :
    (i,(addr p x l).2.1/2^(l-i),(addr p x l).2.2/2^(l-i)) = addr p x i := by
  have e (t : ℝ) (ht : 0 ≤ t) : ⌊2^l*t⌋₊/2^(l-i) = ⌊2^i*t⌋₊ := by
    have a : 2^l*t / ((2^(l-i) : ℕ):ℝ) = 2^i*t := by
      push_cast
      apply (div_eq_iff (by positivity)).mpr
      rw [mul_right_comm,← pow_add,Nat.add_sub_of_le h.le]
    apply Int.ofNat_inj.mp
    rw [Int.natCast_ediv,← Int.floor_toNat,← Int.floor_toNat,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ 2^l*t)),
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity : 0 ≤ 2^i*t)),
      ← Int.floor_div_natCast,a]
  obtain ⟨hu,hv⟩ := (p.mem_iff _).mp hx
  exact Prod.ext rfl (Prod.ext (e _ hu.1) (e _ hv.1))

lemma covering_leaf {a : Params} (hd : 0 < a.deepFactor) (hx : x ∈ p.domain)
    (M : ℕ) (K : Finset Plane) : ∃ i, addr p x i ∈ leaves a M p K := by
  have last : stop a M p K (addr p x (Nat.clog 2 M)) := by
    left
    change (M:ℝ)/2^Nat.clog 2 M < 10000*(1+a.deepFactor)
    have h : (M:ℝ) ≤ 2^Nat.clog 2 M := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) M
    exact ((div_le_one (by positivity)).mpr h).trans_lt (by linarith)
  have e : ∃ i, stop a M p K (addr p x i) := ⟨_,last⟩
  let i := Nat.find e
  obtain ⟨hu,hv⟩ := (p.mem_iff _).mp hx
  have bound {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ⌊2^i*t⌋₊ ∈ Finset.range (2^i) := by
    rw [Finset.mem_range,Nat.floor_lt (mul_nonneg (by positivity) ht.1)]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) ht.2
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.find_min' e last)),Finset.mem_image.mpr
      ⟨_,Finset.mem_product.mpr ⟨bound hu,bound hv⟩,rfl⟩⟩,Nat.find_spec e,?_⟩⟩
  intro l hl
  change ¬ stop a M p K (l,(addr p x i).2.1/2^(i-l),(addr p x i).2.2/2^(i-l))
  rw [addr_parent hx (show l < i from hl)]
  exact Nat.find_min e hl

lemma gauge_bound (p : Period) (x : Plane) : gauge p x ≤ (4/3)*‖x‖ := by
  let y := (rotP p.angle).symm x
  have h : ‖x‖^2 = (y 0)^2+(y 1)^2 := by simpa [y] using norm_sq_coord y
  have ht : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have eq : y 1/Real.sqrt 3 = (Real.sqrt 3*y 1)/3 := by
    field_simp
    nlinarith [congrArg (· * y 1) ht]
  change max |y 0-y 1/Real.sqrt 3| |2*y 1/Real.sqrt 3| ≤ _
  rw [mul_div_assoc,eq]
  have hq : (Real.sqrt 3*y 1)^2 = 3*(y 1)^2 := by rw [mul_pow,ht]
  apply max_le
  · apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    nlinarith [sq_nonneg (y 0+Real.sqrt 3*y 1),sq_nonneg (y 0),sq_nonneg (y 1)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith [sq_nonneg (y 0),sq_nonneg (y 1)]

lemma norm_gauge (p : Period) (x : Plane) : ‖x‖ ≤ 2*gauge p x :=
  (p.norm_uv x).trans (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))

lemma ctr_coords (p : Period) (Q : Cell) :
    p.u (ctr p Q) = (Q.2.1+1/2:ℝ)/2^Q.1 * p.L ∧
    p.v (ctr p Q) = (Q.2.2+1/2:ℝ)/2^Q.1 * p.L := by
  have ht : Real.sqrt 3 ≠ 0 := by positivity
  simp [ctr,Period.u,Period.v,Period.shift,triPoint]
  constructor <;> field_simp
  all_goals ring

lemma inside_addr (hx : x ∈ p.domain) (i : ℕ) :
    gauge p (x-ctr p (addr p x i)) ≤ (p.L/2^i)/2 := by
  have aux (a : ℝ) (ha : 0 ≤ a/p.L) :
      |a-(⌊2^i*(a/p.L)⌋₊+1/2:ℝ)/2^i*p.L| ≤ (p.L/2^i)/2 := by
    have hl := p.pos
    have l := Nat.floor_le (mul_nonneg (by positivity : (0:ℝ) ≤ 2^i) ha)
    have h := Nat.lt_floor_add_one (2^i*(a/p.L))
    generalize ⌊2^i*(a/p.L)⌋₊ = n at l h ⊢
    field_simp at l h
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  obtain ⟨hu,hv⟩ := (p.mem_iff _).mp hx
  change max |p.u _| |p.v _| ≤ _
  rw [(p.uv_sub _ _).1,(p.uv_sub _ _).2,(ctr_coords _ _).1,(ctr_coords _ _).2]
  exact max_le (aux _ hu.1) (aux _ hv.1)

lemma liftAt_eq {z : Plane} (h : gauge p (x-z) < p.L/2) : liftAt p z x = x := by
  have fl {a : ℝ} (ha : |a| < p.L/2) : ⌊a/p.L + 1/2⌋ = 0 := by
    have e := abs_lt.mp ha
    apply Int.floor_eq_zero_iff.mpr
    constructor
    · linarith [(le_div_iff₀ p.pos).mpr (by linarith : -(1/2)*p.L ≤ a)]
    linarith [(div_lt_iff₀ p.pos).mpr (by linarith : a < 1/2*p.L)]
  obtain ⟨hu,hv⟩ := max_lt_iff.mp h
  unfold liftAt
  dsimp only
  rw [fl hu,fl hv,show ((0,0):Lattice) = 0 from rfl,p.shift_zero,sub_zero]

end Orient.Concrete.Code

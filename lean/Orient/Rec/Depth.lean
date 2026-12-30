import Orient.Rec.Packing

/-! Last estimate of (4.6). Assign each free label to the finest quartering
whose side still dominates its distance to the fixed set. -/
noncomputable section
open Set LJ
open scoped Classical
namespace Orient.Rec

def size (M l : ℕ) := max 1 ((M:ℝ)/2^l)

lemma choose_level {M : ℕ} {d : ℝ} (h : d < 3*M) :
    ∃ l ∈ Finset.range (Nat.clog 2 M+1), d < 3*size M l ∧ size M l ≤ 1+max 0 d := by
  let I := (Finset.range (Nat.clog 2 M+1)).filter fun l => d < 3*size M l
  have hh : I.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
    simp only [size,pow_zero,div_one]
    exact h.trans_le (by gcongr; exact le_max_right _ _)
  let l := I.max' hh
  obtain ⟨hl,hd⟩ := Finset.mem_filter.mp (I.max'_mem hh)
  refine ⟨l,hl,hd,max_le (le_add_of_nonneg_right (le_max_left _ _)) ?_⟩
  by_cases t : l < Nat.clog 2 M
  · have e : 3*size M (l+1) ≤ d := by
      by_contra! e
      have := Finset.le_max' I (l+1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e⟩)
      exact (Nat.lt_succ_self l).not_ge this
    have le : (M:ℝ)/2^(l+1) ≤ size M (l+1) := le_max_right _ _
    rw [pow_succ,show (M:ℝ)/(2^l*2) = M/2^l/2 by ring] at le
    linarith [le_max_right (0:ℝ) d,Nat.cast_nonneg (α := ℝ) M,
      show 0 ≤ (M:ℝ)/2^l by positivity]
  have g : (M:ℝ) ≤ 2^l := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) M).trans
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt t))
  exact ((div_le_one (by positivity)).mpr g).trans (le_add_of_nonneg_right (le_max_left _ _))

variable {p : Period} {M : ℕ} {ℓ η : ℝ} {b : Record} {y : b.Space}

lemma diameter (p : Period) (x z : Plane) : sepDist p x z ≤ 2*p.L := by
  have eq (a : Plane) : Record.cellIndex p 1 (p.wrap a) = (0,0) := by
    obtain ⟨ha,hb⟩ := (p.mem_iff _).mp (p.wrap_spec a).1
    change (⌊(1:ℕ)*p.u _/p.L⌋,⌊(1:ℕ)*p.v _/p.L⌋) = _
    simp only [Nat.cast_one,one_mul,Int.floor_eq_zero_iff.mpr ha,Int.floor_eq_zero_iff.mpr hb]
  rw [← p.sep_wrap x z]
  apply (p.sep_le_norm _ _).trans
  simpa using p.same_cell (by decide : 0 < 1) ((eq x).trans (eq z).symm)

def depthAt (b : Record) (p : Period) (ℓ : ℝ) (x : Plane) :=
  (⨅ z : b.K, sepDist p x z.val) / ℓ

lemma near_cells {α : Type} {s : Finset α} {f : α → Plane}
    (hη : 0 < η) (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hk : b.K.Nonempty)
    (l : ℕ) (hs : Apart p η s f) (hd : ∀ i ∈ s, depthAt b p ℓ (f i) < 3*size M l) :
    (s.card:ℝ) ≤ ((b.K.image (Record.cellIndex p (2^l))).card:ℝ) *
      (20*ℓ/η+5)^2 * (size M l)^2 := by
  let idx := Record.cellIndex p (2^l)
  let A := b.K.image idx
  choose! g hg using fun a (ha : a ∈ A) => Finset.mem_image.mp ha
  let u := size M l
  have hu : 1 ≤ u := le_max_left _ _
  have up : 0 < u := by linarith
  have cover (i) (hi : i ∈ s) : ∃ z ∈ A.image g, sepDist p (f i) z < 5*u*ℓ := by
    have : Nonempty b.K := hk.to_subtype
    have lt := (div_lt_iff₀ hl).mp (hd i hi)
    obtain ⟨x,hx⟩ := (ciInf_lt_iff ⟨0,by rintro _ ⟨w,rfl⟩; exact p.sep_nonneg _ _⟩).mp lt
    have ha : idx x.val ∈ A := Finset.mem_image_of_mem idx x.property
    refine ⟨_,Finset.mem_image_of_mem g ha,(p.sep_triangle _ x.val _).trans_lt ?_⟩
    have he := (p.sep_le_norm _ _).trans (p.same_cell (by positivity : 0 < 2^l)
      (hg _ ha).2.symm)
    rw [hp,Nat.cast_pow,Nat.cast_ofNat] at he
    have hle := mul_le_mul_of_nonneg_right (show (M:ℝ)/2^l ≤ u from le_max_right _ _) hl.le
    change sepDist p (f i) x.val < 3*u*ℓ at hx
    rw [mul_div_right_comm] at he
    linarith
  refine (count_near hη (by positivity) hs cover).trans ?_
  rw [mul_assoc _ ((20*ℓ/η+5)^2)]
  refine mul_le_mul (Nat.cast_le.mpr Finset.card_image_le) ?_ (sq_nonneg _) (by positivity)
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  change 4*(5*u*ℓ)/η+5 ≤ (20*ℓ/η+5)*u
  rw [show 4*(5*u*ℓ)/η = 20*ℓ/η*u by ring]
  linarith

theorem depth_bound (hη : 0 < η) (hl : 0 < ℓ) (hp : p.L = M*ℓ) (hk : b.K.Nonempty)
    (hs : Apart p η Finset.univ y) :
    b.depth p ℓ y ≤ b.fixed + (20*ℓ/η+5)^2 * b.occupied p M := by
  let d (i : Fin b.free) := depthAt b p ℓ (y i)
  have hd (i) : 0 ≤ d i :=
    div_nonneg (Real.iInf_nonneg fun _ => p.sep_nonneg _ _) hl.le
  obtain ⟨z,hz⟩ := hk
  have ht (i) : d i < 3*M := by
    apply (div_lt_iff₀ hl).mpr
    have e : (⨅ w : b.K, sepDist p (y i) w.val) ≤ sepDist p (y i) z :=
      ciInf_le (f := fun w : b.K => sepDist p (y i) w.val)
        ⟨0,by rintro _ ⟨_,rfl⟩; exact p.sep_nonneg _ _⟩ ⟨z,hz⟩
    exact e.trans_lt ((diameter p _ _).trans_lt (by linarith [p.pos]))
  choose l hm hlt hle using fun i => choose_level (ht i)
  let I := Finset.range (Nat.clog 2 M+1)
  let c (a : ℕ) := (b.K.image (Record.cellIndex p (2^a))).card
  let C := (20*ℓ/η+5)^2
  change (b.fixed:ℝ) + ∑ i, ((1+d i)^2)⁻¹ ≤ b.fixed + C * ↑(∑ a ∈ I, c a)
  rw [Nat.cast_sum,Finset.mul_sum,← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (g := l) (t := I) (fun i _ => hm i) (fun i => ((1+d i)^2)⁻¹)]
  apply add_le_add_right
  refine Finset.sum_le_sum fun a _ => ?_
  let U := Finset.univ.filter fun i => l i = a
  have hc : (U.card:ℝ) ≤ c a * C * size M a ^ 2 := by
    refine near_cells (b := b) hη hl hp ⟨z,hz⟩ a (hs.mono (Finset.filter_subset _ _)) ?_
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2]
    exact hlt i
  have hu : 0 < size M a := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc
    _ ≤ ∑ _i ∈ U, ((size M a)^2)⁻¹ := by
      refine Finset.sum_le_sum fun i hi => inv_anti₀ (by positivity) (pow_le_pow_left₀ hu.le ?_ _)
      simpa only [(Finset.mem_filter.mp hi).2,max_eq_right (hd i)] using hle i
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm C]
      exact hc

end Orient.Rec

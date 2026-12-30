import Orient.Swap.Loc.Bounds

/-! Exact support of every contrast, including all twelve rotated or
reflected copies and the extra unit-scale face difference. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {s k : ℕ} {v w : Lattice} {F G : Patch}

lemma turn_radius (i : Fin 6) (b : Bool) (u : Lattice) (h : rad u ≤ 2*s) :
    hex (turn i b u) ≤ 4*s := by
  unfold rad at h
  cases b <;> fin_cases i <;> simp [turn,hex,rad,eu] <;> omega

lemma cell_congr (h : ∀ u, rad u ≤ 2*s → F u = G u)
    (x : -(s:ℤ) ≤ v.1 ∧ v.1 < 2*s) (y : -(s:ℤ) ≤ v.2 ∧ v.2 < 2*s) :
    cell F v = cell G v := by
  rw [Concrete.cell,Concrete.cell,h v (by unfold rad; omega),h (v+(1,0)) (by simp [rad]; omega),
    h (v+(0,1)) (by simp [rad]; omega),h (v+(1,1)) (by simp [rad]; omega)]

lemma grad_congr (h : ∀ u, rad u ≤ 2*s → F u = G u) {m : ℕ} (hm : m ≤ 2*s)
    (x : -(s:ℤ) ≤ v.1 ∧ v.1 ≤ 0) (y : -(s:ℤ) ≤ v.2 ∧ v.2 ≤ 0) :
    grad F m v = grad G m v := by
  unfold grad
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hi
  have := Finset.mem_range.mp hj
  apply cell_congr h <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega

lemma test_local (h : ∀ u, hex u ≤ 4*s → F u = G u)
    {t : Patch → Plane × Plane} (ht : t ∈ tests s) : t F = t G := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hi
  have e (u) (hu : rad u ≤ 2*s) : (F ∘ turn i b) u = (G ∘ turn i b) u :=
    h _ (turn_radius _ _ _ hu)
  rcases List.mem_append.mp hb with hd|hd
  · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp hd
    dsimp only
    rw [grad_congr (v := 0) e (by omega : s ≤ 2*s) (by simp) (by simp)]
    apply congrArg (grad (G ∘ turn i b) s 0 - ·)
    apply grad_congr e le_rfl
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> simp
  by_cases hs : s = 1
  · subst s
    rw [ite_eq_left rfl,List.mem_singleton] at hd
    subst t
    dsimp only
    rw [e (1,0) (by decide),e (0,1) (by decide),e 0 (by decide),e (-1,1) (by decide)]
  simp [hs] at hd

lemma scaled_congr (a : Params)
    (h : ∀ u, hex u ≤ 4*2^k → F (v+u) = G (w+u)) : scaled a F v k = scaled a G w k := by
  unfold scaled lengths
  apply congrArg (List.map _)
  exact List.map_congr_left fun _ ht => congrArg frob
    (test_local (F := fun u => F (v+u)) (G := fun u => G (w+u)) h ht)

lemma scaled_nn {a : Params} (hb : 0 < a.b) {z : ℝ} (hz : z ∈ scaled a F v k) : 0 ≤ z := by
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg hb.le (Real.sqrt_nonneg _))

lemma test_size {a : Params} {j : ℕ} (rs : RefillScale a) (n : Numeric a)
    (hk : k ≤ a.topBit j) : 16*2^k ≤ a.R j := by
  let R := (a.R j:ℝ)
  have big : 16^4 ≤ R := (by norm_num : (16:ℝ)^4 ≤ 10^10).trans (rs.large.trans (radius_ge n j))
  have hr := rs.one n j
  have e : 1 ≤ ⌊R^(3/4:ℝ)⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hr (by norm_num))
  have b : ((2^k:ℕ):ℝ) ≤ R^(3/4:ℝ) := by
    refine (Nat.cast_le.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans
      (Nat.pow_log_le_self _ (by omega : ⌊R^(3/4:ℝ)⌋₊ ≠ 0)))).trans (Nat.floor_le ?_)
    positivity
  have d : 16 ≤ R^(1/4:ℝ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) big (by norm_num : (0:ℝ) ≤ 1/4))
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)]
    norm_num
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul d b (by positivity) (by positivity)).trans_eq (by
    rw [← Real.rpow_add (show 0 < R from zero_lt_one.trans_le hr)]
    norm_num [R])

end Orient.Swap

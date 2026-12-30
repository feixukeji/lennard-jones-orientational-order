import Orient.Records

/-! Finite continuation on a disc. A section is propagated outwards in thin
layers by contracting each new disc onto the preceding one. -/
open LJ Metric Set AffineMap
noncomputable section
namespace Orient.Rigid

lemma chain_bound {s : Set Plane} (hs : Convex ℝ s) {f : Plane → Plane}
    {h e : ℝ} (hh : 0 < h) (he : 0 ≤ e)
    (localBound : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ h → dist (f x) (f y) ≤ dist x y + e)
    {x y : Plane} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ dist x y + (dist x y / h + 1) * e := by
  have aux (n : ℕ) (y : Plane) (hy : y ∈ s) (hd : dist x y ≤ n * h) :
      dist (f x) (f y) ≤ dist x y + n * e := by
    induction n generalizing y with
    | zero =>
      have : x = y := dist_le_zero.mp (by simpa using hd)
      simp [this]
    | succ n ih =>
      push_cast at hd ⊢
      let t := (n : ℝ) / (n + 1)
      have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,
        (div_le_one (by positivity)).mpr (by linarith)⟩
      let p := lineMap x y t
      have hp : p ∈ s := hs.lineMap_mem hx hy ht
      have h₁ : dist x p = t * dist x y := by
        rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
      have h₂ : dist p y = (1-t) * dist x y := by
        rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      have ht' : t * (n + 1 : ℝ) = n := div_mul_cancel₀ _ (by positivity)
      have a := mul_le_mul_of_nonneg_left hd ht.1
      rw [← mul_assoc, ht'] at a
      have b := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ht.2)
      rw [← mul_assoc, sub_mul _ _ ((n:ℝ)+1), ht'] at b
      have h₃ := ih p hp (h₁.le.trans a)
      have h₄ := localBound p hp y hy (by rw [h₂]; linarith)
      linarith [dist_triangle (f x) (f p) (f y)]
  have le := Nat.le_ceil (dist x y / h)
  have lt := Nat.ceil_lt_add_one (show 0 ≤ dist x y / h by positivity)
  exact (aux _ _ hy ((div_le_iff₀ hh).mp le)).trans
    (by gcongr)

lemma propagate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : Convex ℝ s) {h : ℝ} (hh : 0 < h)
    {P : V → Prop} {x : V} (hx : x ∈ s) (init : P x)
    (step : ∀ p ∈ s, ∀ y ∈ s, dist p y ≤ h → P p → P y) :
    ∀ y ∈ s, P y := by
  intro y hy
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / h)
  have hd := ((div_lt_iff₀ hh).mp hn).le
  clear hn
  induction n generalizing y with
  | zero =>
    have : x = y := dist_le_zero.mp (by simpa using hd)
    rwa [← this]
  | succ n ih =>
    push_cast at hd
    by_cases hxy : dist x y ≤ h
    · exact step x hx y hy hxy init
    have hp : 0 < dist x y := hh.trans (lt_of_not_ge hxy)
    let t := 1 - h / dist x y
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ((div_le_one hp).mpr (le_of_not_ge hxy)),
      sub_le_self _ (by positivity)⟩
    have he : t * dist x y = dist x y - h := by
      unfold t
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    have hm := hs.lineMap_mem hx hy ht
    refine step _ hm _ hy ?_ (ih _ hm ?_)
    · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), sub_mul, he]
      linarith
    · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1, he]
      linarith

variable {α : Type} {o : Plane} {h R : ℝ}

structure SectionOn (o : Plane) (r h : ℝ) (P : Plane → α → Prop)
    (L : Plane → α → Plane → α → Prop) (a : α) (f : Plane → α) : Prop where
  start : f o = a
  valid : ∀ x ∈ closedBall o r, P x (f x)
  link : ∀ x ∈ closedBall o r, ∀ y ∈ closedBall o r, dist x y ≤ h → L x (f x) y (f y)

theorem spread (hR : 0 ≤ R) (hh : 0 < h) (P : Plane → α → Prop)
    (L : Plane → α → Plane → α → Prop) {a : α} (init : P o a)
    (refl : ∀ x b, P x b → L x b x b)
    (step : ∀ r, 0 ≤ r → r ≤ R → ∀ f, SectionOn o r h P L a f →
      ∀ p ∈ closedBall o r, ∀ x ∈ closedBall o R, dist p x ≤ h →
        ∃ b, P x b ∧ L p (f p) x b)
    (square : ∀ p b q c x d y e, P p b → P q c → P x d → P y e →
      dist p x ≤ h → dist q y ≤ h → dist p q ≤ h → dist x y ≤ h →
      L p b x d → L q c y e → L p b q c → L x d y e) :
    ∃ f, SectionOn o R h P L a f := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (R / h)
  suffices ∀ n : ℕ, ∃ f, SectionOn o (min R (n*h)) h P L a f by
    simpa [min_eq_left ((div_lt_iff₀ hh).mp hn).le] using this n
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, min_eq_right hR]
    refine ⟨fun _ => a, rfl, ?_, ?_⟩
    · simpa using init
    · simpa [hh.le] using refl o a init
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    push_cast
    let r := min R (m*h)
    let s := min R ((m+1:ℝ)*h)
    have hr : 0 ≤ r := le_min hR (by positivity)
    let t := (m:ℝ)/(m+1)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; positivity,
      (div_le_one (by positivity)).mpr (by linarith)⟩
    let p (x : Plane) := lineMap o x t
    have po : p o = o := by simp [p]
    have pinfo (x : Plane) (hx : x ∈ closedBall o s) :
        p x ∈ closedBall o r ∧ dist (p x) x ≤ h := by
      have h₀ := mem_closedBall.mp hx
      have a := mul_le_mul_of_nonneg_left (h₀.trans (min_le_right _ _)) ht.1
      have b := mul_le_mul_of_nonneg_left (h₀.trans (min_le_right _ _)) (sub_nonneg.mpr ht.2)
      have ht' : t * (m+1:ℝ) = m := div_mul_cancel₀ _ (by positivity)
      rw [← mul_assoc, ht'] at a
      rw [← mul_assoc, sub_mul _ _ ((m:ℝ)+1), ht'] at b
      unfold p
      rw [mem_closedBall, dist_lineMap_left, dist_lineMap_right, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), dist_comm o x]
      exact ⟨le_min ((mul_le_of_le_one_left dist_nonneg ht.2).trans
        (h₀.trans (min_le_left _ _))) a, by linarith⟩
    have extend (x : Plane) : ∃ b, (x = o → b = a) ∧
        (x ∈ closedBall o s → P x b ∧ L (p x) (f (p x)) x b) := by
      by_cases hx : x = o
      · subst x
        exact ⟨a, fun _ => rfl, fun _ => ⟨init, by rw [po, hf.start]; exact refl _ _ init⟩⟩
      by_cases hxs : x ∈ closedBall o s
      · obtain ⟨hp, hd⟩ := pinfo x hxs
        obtain ⟨b, hb⟩ := step r hr (min_le_left _ _) f hf (p x) hp x
          (closedBall_subset_closedBall (min_le_left _ _) hxs) hd
        exact ⟨b, fun h => (hx h).elim, fun _ => hb⟩
      exact ⟨a, fun h => (hx h).elim, fun h => (hxs h).elim⟩
    choose g hg hlink using extend
    refine ⟨g, hg _ rfl, fun x hx => (hlink x hx).1, ?_⟩
    intro x hx y hy hd
    obtain ⟨hpx, dx⟩ := pinfo x hx
    obtain ⟨hpy, dy⟩ := pinfo y hy
    have hpq : dist (p x) (p y) ≤ h := by
      unfold p
      rw [lineMap_apply_module, lineMap_apply_module, dist_add_left, dist_eq_norm,
        ← smul_sub, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hd
    exact square _ _ _ _ _ _ _ _ (hf.valid _ hpx) (hf.valid _ hpy)
      (hlink x hx).1 (hlink y hy).1 dx dy hpq hd (hlink x hx).2 (hlink y hy).2
      (hf.link _ hpx _ hpy hpq)

end Orient.Rigid

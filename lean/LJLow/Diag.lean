import LJLow.Planar
import Mathlib.Tactic.Ring

/-!
# Lemma 12.1 (c): the diagonals are bridges

If a unit square has two opposite corners `x`, `x'` in the connected set `D` and the two others `y`,
`y'` outside, then `y` and `y'` are not connected outside of `D` when this square is not used.  The
paper uses the Jordan curve theorem.  Here `S` is the parity of the winding number around the unit
squares of the closed curve which consists of a path in `D` from `x` to `x'` and of `x' y x`.
-/

namespace LJ.Low

/-- The diagonals of Lemma 12.1 (c): `u`, `v ∉ D` are opposite corners of a unit square whose other
corners are in `D`. -/
def IsDiag (D : Set Site) (u v : Site) : Prop :=
  ∃ d, IsDir d ∧ v = u + d + rot d ∧ u ∉ D ∧ v ∉ D ∧ u + d ∈ D ∧ u + rot d ∈ D

lemma IsDiag.symm {D : Set Site} {u v : Site} (h : IsDiag D u v) : IsDiag D v u := by
  obtain ⟨d, hd, rfl, h1, h2, h3, h4⟩ := h
  refine ⟨-d, hd.neg, ?_, h2, h1, ?_, ?_⟩
  · rw [rot_neg]; abel
  · rwa [add_right_comm, add_neg_cancel_right]
  · rwa [rot_neg, add_neg_cancel_right]

/-- Sum of a function over the four bonds at `v`. -/
def bondSum (φ : Site → Site → ZMod 2) (v : Site) : ZMod 2 :=
  φ v (v.1 + 1, v.2) + φ v (v.1, v.2 + 1) + φ v (v.1 - 1, v.2) + φ v (v.1, v.2 - 1)

lemma bondSum_add (φ ψ : Site → Site → ZMod 2) (v : Site) :
    bondSum (fun a b => φ a b + ψ a b) v = bondSum φ v + bondSum ψ v := by
  unfold bondSum; ring

lemma bondSum_single {v c : Site} (h : Nbr v c) :
    bondSum (fun _ w => if w = c then 1 else 0) v = 1 := by
  obtain ⟨v1, v2⟩ := v
  have e1 : ¬ v1 + 1 = v1 - 1 := by omega
  have e2 : ¬ v1 - 1 = v1 + 1 := by omega
  have e3 : ¬ v2 + 1 = v2 - 1 := by omega
  have e4 : ¬ v2 - 1 = v2 + 1 := by omega
  rcases nbr_iff.mp h with rfl | rfl | rfl | rfl <;> simp [bondSum, e1, e2, e3, e4]

lemma bondSum_congr {φ ψ : Site → Site → ZMod 2} {v : Site} (h : ∀ w, φ v w = ψ v w) :
    bondSum φ v = bondSum ψ v := by
  simp only [bondSum, h]

lemma bondSum_edge {a b : Site} (h : Nbr a b) (v : Site) :
    bondSum (fun u w => if s(u, w) = s(a, b) then 1 else 0) v =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  have hab : a ≠ b := fun e => not_nbr_self a (e ▸ h)
  by_cases h1 : v = a
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
    refine Eq.trans (bondSum_congr fun w => if_congr ?_ rfl rfl) (bondSum_single h)
    rw [Sym2.eq_iff]
    exact ⟨fun h => h.elim (fun h => h.2) (fun h => (hab h.1).elim), fun h => Or.inl ⟨rfl, h⟩⟩
  · by_cases h2 : v = b
    · subst h2
      rw [ite_eq_left rfl, ite_eq_right h1, zero_add]
      refine Eq.trans (bondSum_congr fun w => if_congr ?_ rfl rfl) (bondSum_single h.symm)
      rw [Sym2.eq_iff]
      exact ⟨fun h => h.elim (fun h => (h1 h.1).elim) (fun h => h.2), fun h => Or.inr ⟨rfl, h⟩⟩
    · rw [ite_eq_right h1, ite_eq_right h2, add_zero,
        show (0 : ZMod 2) = bondSum (fun _ _ => 0) v by simp [bondSum]]
      refine bondSum_congr fun w => ite_eq_right ?_
      rw [Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact h1 h
      · exact h2 h

lemma bondSum_walk {G : SimpleGraph Site} (hG : ∀ u v, G.Adj u v → Nbr u v) {a b : Site}
    (p : G.Walk a b) (v : Site) :
    bondSum (fun u w => (p.edges.count s(u, w) : ZMod 2)) v =
      (if v = a then 1 else 0) + if v = b then 1 else 0 := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.count_nil, Nat.cast_zero, bondSum, add_zero]
    split_ifs <;> decide
  | @cons a c b hac q ih =>
    have h1 : (fun u w => (((SimpleGraph.Walk.cons hac q).edges.count s(u, w) : ℕ) : ZMod 2)) =
        fun u w => ((q.edges.count s(u, w) : ℕ) : ZMod 2) + if s(u, w) = s(a, c) then 1 else 0 := by
      funext u w
      rw [SimpleGraph.Walk.edges_cons, List.count_cons]
      by_cases h : s(u, w) = s(a, c)
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1, bondSum_add, ih, bondSum_edge (hG _ _ hac)]
    split_ifs <;> decide

/-- Lemma 12.1 (c): `y` and `y'` are not connected by a graph `K` outside of `D` which consists of
bonds and of diagonals different from `yy'`. -/
theorem diag_not_reachable {D : Set Site} (hD : PConn D) {y y' : Site} (hy : IsDiag D y y')
    {K : SimpleGraph Site} (hK : ∀ u v, K.Adj u v → u ∉ D ∧ v ∉ D ∧ (Nbr u v ∨ IsDiag D u v) ∧
      s(u, v) ≠ s(y, y')) : ¬ K.Reachable y y' := by
  -- it suffices to treat two of the four orientations
  suffices main : ∀ {y y' d : Site}, (d = (0, 1) ∨ d = (-1, 0)) → y' = y + d + rot d → y ∉ D →
      y' ∉ D → y + d ∈ D → y + rot d ∈ D →
      (∀ u v, K.Adj u v → u ∉ D ∧ v ∉ D ∧ (Nbr u v ∨ IsDiag D u v) ∧ s(u, v) ≠ s(y, y')) →
      ¬ K.Reachable y y' by
    have hy2 := hy.symm
    obtain ⟨d, hd, h1, h2, h3, h4, h5⟩ := hy
    rcases hd with rfl | rfl | rfl | rfl
    · -- exchange `y` and `y'`
      subst h1
      intro hr
      refine main (y := y + (1, 0) + rot (1, 0)) (y' := y) (d := (-1, 0)) (Or.inr rfl) ?_ h3 h2 ?_ ?_
        ?_ hr.symm
      · ext <;> simp [rot]
      · convert h5 using 1; ext <;> simp [rot]
      · convert h4 using 1; ext <;> simp [rot]
      · intro u v huv
        obtain ⟨a, b, c, e⟩ := hK u v huv
        exact ⟨a, b, c, by rwa [Sym2.eq_swap (a := y + (1, 0) + rot (1, 0))]⟩
    · exact main (Or.inl rfl) h1 h2 h3 h4 h5 hK
    · exact main (Or.inr rfl) h1 h2 h3 h4 h5 hK
    · subst h1
      intro hr
      refine main (y := y + (0, -1) + rot (0, -1)) (y' := y) (d := (0, 1)) (Or.inl rfl) ?_ h3 h2 ?_ ?_
        ?_ hr.symm
      · ext <;> simp [rot]
      · convert h5 using 1; ext <;> simp [rot]
      · convert h4 using 1; ext <;> simp [rot]
      · intro u v huv
        obtain ⟨a, b, c, e⟩ := hK u v huv
        exact ⟨a, b, c, by rwa [Sym2.eq_swap (a := y + (0, -1) + rot (0, -1))]⟩
  clear hy hK
  intro y y' d hd hy' hyD hy'D hx hx' hK
  have hdir : IsDir d := by rcases hd with rfl | rfl <;> simp [IsDir]
  obtain ⟨p⟩ := hD _ hx _ hx'
  let z : Site → Site → ZMod 2 := fun u w => ((p.edges.count s(u, w) : ℕ) : ZMod 2) +
    ((if s(u, w) = s(y, y + d) then 1 else 0) + if s(u, w) = s(y, y + rot d) then 1 else 0)
  have hzsymm : ∀ u w, z u w = z w u := by
    intro u w
    simp only [z, Sym2.eq_swap (a := u)]
  have hzsum : ∀ v, bondSum z v = 0 := by
    intro v
    show bondSum (fun u w => ((p.edges.count s(u, w) : ℕ) : ZMod 2) +
      ((if s(u, w) = s(y, y + d) then 1 else 0) + if s(u, w) = s(y, y + rot d) then 1 else 0)) v = 0
    rw [bondSum_add, bondSum_add (fun u w => if s(u, w) = s(y, y + d) then 1 else 0),
      bondSum_walk (G := gr D) (fun _ _ h => h.2.2) p, bondSum_edge (hdir.nbr y), bondSum_edge (hdir.rot.nbr y)]
    split_ifs <;> decide
  have hzp : ∀ u w, u ∉ D → p.edges.count s(u, w) = 0 := by
    intro u w hu
    rw [List.count_eq_zero]
    exact fun h => hu (p.adj_of_mem_edges h).1
  have hz0 : ∀ u w, u ∉ D → u ≠ y → z u w = 0 := by
    intro u w hu huy
    simp only [z]
    rw [hzp u w hu, ite_eq_right, ite_eq_right]
    · simp
    · rw [Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact huy h
      · exact hu (h ▸ hx')
    · rw [Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact huy h
      · exact hu (h ▸ hx)
  have hzy : ∀ w, z y w = (if w = y + d then 1 else 0) + if w = y + rot d then 1 else 0 := by
    intro w
    simp only [z]
    rw [hzp y w hyD, Nat.cast_zero, zero_add]
    congr 1
    · refine if_congr ?_ rfl rfl
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact (hyD (h ▸ hx)).elim
      · exact fun h => Or.inl ⟨rfl, h⟩
    · refine if_congr ?_ rfl rfl
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact (hyD (h ▸ hx')).elim
      · exact fun h => Or.inl ⟨rfl, h⟩
  -- the winding number of the unit square with lower left corner `(m, n)`
  obtain ⟨S, hS1, hS2⟩ := exists_potential (fun m n => z (m + 1, n) (m + 1, n + 1))
    (fun m n => z (m, n + 1) (m + 1, n + 1)) (by
      intro m n
      have h := hzsum (m + 1, n + 1)
      simp only [bondSum, add_sub_cancel_right] at h
      rw [hzsymm (m + 1, n), hzsymm (m, n + 1)]
      show z (m + 1, n + 1) (m + 1, n) + z (m + 1, n + 1) (m + 1 + 1, n + 1) =
        z (m + 1, n + 1) (m, n + 1) + z (m + 1, n + 1) (m + 1, n + 1 + 1)
      have h2 : ∀ a b c e : ZMod 2, a + b + c + e = 0 → e + a = c + b := by decide
      exact h2 _ _ _ _ h)
  have hS1' : ∀ m n : ℤ, S (m + 1) n = S m n + z (m + 1, n) (m + 1, n + 1) := hS1
  have hS2' : ∀ m n : ℤ, S m (n + 1) = S m n + z (m, n + 1) (m + 1, n + 1) := hS2
  obtain ⟨a, b⟩ := y
  -- the function `S` is constant along the edges of `K`
  have hdiag : ∀ m n : ℤ, ((m, n) : Site) ∉ D → ((m + 1, n + 1) : Site) ∉ D →
      s(((m, n) : Site), ((m + 1, n + 1) : Site)) ≠ s((a, b), y') → S (m + 1) (n + 1) = S m n := by
    intro m n h1 h2 hne
    rw [hS2', hS1']
    have e1 : z (m + 1, n + 1) (m + 1 + 1, n + 1) = 0 := by
      by_cases h : ((m + 1, n + 1) : Site) = (a, b)
      · rw [h, hzy]
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl <;> simp [rot, ← h.1, ← h.2] <;> omega
      · exact hz0 _ _ h2 h
    have e2 : z (m + 1, n) (m + 1, n + 1) = 0 := by
      rw [hzsymm]
      by_cases h : ((m + 1, n + 1) : Site) = (a, b)
      · rw [h, hzy]
        have h' := h
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl
        · simp [rot, ← h.1, ← h.2]; omega
        · exfalso
          refine hne ?_
          rw [Sym2.eq_iff]
          refine Or.inr ⟨?_, h'⟩
          rw [hy', ← h']
          ext <;> simp [rot]
      · exact hz0 _ _ h2 h
    rw [e1, e2, add_zero, add_zero]
  have hanti : ∀ m n : ℤ, ((m + 1, n) : Site) ∉ D → ((m, n + 1) : Site) ∉ D →
      s(((m + 1, n) : Site), ((m, n + 1) : Site)) ≠ s((a, b), y') → S (m + 1) n = S m (n + 1) := by
    intro m n h1 h2 hne
    rw [hS2', hS1']
    have e1 : z (m + 1, n) (m + 1, n + 1) = 0 := by
      by_cases h : ((m + 1, n) : Site) = (a, b)
      · rw [h, hzy]
        have h' := h
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl
        · exfalso
          refine hne ?_
          rw [Sym2.eq_iff]
          refine Or.inl ⟨h', ?_⟩
          rw [hy', ← h']
          ext <;> simp [rot]
        · simp [rot, ← h.1, ← h.2]
      · exact hz0 _ _ h1 h
    have e2 : z (m, n + 1) (m + 1, n + 1) = 0 := by
      by_cases h : ((m, n + 1) : Site) = (a, b)
      · rw [h, hzy]
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl <;> simp [rot, ← h.1, ← h.2] <;> omega
      · exact hz0 _ _ h2 h
    rw [e1, e2]
  have hright : ∀ m n : ℤ, ((m, n) : Site) ∉ D → ((m + 1, n) : Site) ∉ D →
      S (m + 1) n = S m n := by
    intro m n h1 h2
    rw [hS1']
    have e1 : z (m + 1, n) (m + 1, n + 1) = 0 := by
      by_cases h : ((m + 1, n) : Site) = (a, b)
      · rw [h, hzy]
        have h' := h
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl
        · exfalso
          refine h1 ?_
          convert hx' using 1
          rw [← h']; ext <;> simp [rot]
        · simp [rot, ← h.1, ← h.2]
      · exact hz0 _ _ h2 h
    rw [e1, add_zero]
  have hup : ∀ m n : ℤ, ((m, n) : Site) ∉ D → ((m, n + 1) : Site) ∉ D →
      S m (n + 1) = S m n := by
    intro m n h1 h2
    rw [hS2']
    have e1 : z (m, n + 1) (m + 1, n + 1) = 0 := by
      by_cases h : ((m, n + 1) : Site) = (a, b)
      · rw [h, hzy]
        rw [Prod.mk.injEq] at h
        rcases hd with rfl | rfl <;> simp [rot, ← h.1, ← h.2] <;> omega
      · exact hz0 _ _ h2 h
    rw [e1, add_zero]
  have hconst : ∀ u v, K.Adj u v → S u.1 u.2 = S v.1 v.2 := by
    rintro ⟨m, n⟩ v huv
    obtain ⟨h1, h2, h3, h4⟩ := hK _ _ huv
    have h5 : Star (m, n) v := by
      rcases h3 with h3 | ⟨d', hd', rfl, _⟩
      · exact h3.star
      · exact star_diag hd' _
    rcases star_iff.mp h5 with h5 | rfl | rfl | rfl | rfl
    · rcases nbr_iff.mp h5 with rfl | rfl | rfl | rfl
      · exact (hright m n h1 h2).symm
      · exact (hup m n h1 h2).symm
      · have := hright (m - 1) n h2 (by rwa [sub_add_cancel])
        rwa [sub_add_cancel] at this
      · have := hup m (n - 1) h2 (by rwa [sub_add_cancel])
        rwa [sub_add_cancel] at this
    · exact (hdiag m n h1 h2 h4).symm
    · have := hanti (m - 1) n (by rwa [sub_add_cancel]) h2 (by rwa [sub_add_cancel])
      rwa [sub_add_cancel] at this
    · have := hdiag (m - 1) (n - 1) h2 (by rwa [sub_add_cancel, sub_add_cancel])
        (by rw [sub_add_cancel, sub_add_cancel, Sym2.eq_swap]; exact h4)
      rwa [sub_add_cancel, sub_add_cancel] at this
    · have := hanti m (n - 1) h2 (by rwa [sub_add_cancel])
        (by rw [sub_add_cancel, Sym2.eq_swap]; exact h4)
      rw [sub_add_cancel] at this
      exact this.symm
  have hconst' : ∀ w, K.Reachable (a, b) w → S a b = S w.1 w.2 := by
    intro w hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    clear hK
    induction hr with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hconst _ _ hbc)
  intro hr
  have h1 : S a b = S y'.1 y'.2 := hconst' y' hr
  -- but it takes different values at `y` and `y'`
  have h2 : S a b = S y'.1 y'.2 + 1 := by
    rcases hd with rfl | rfl
    · have e0 : y' = (a - 1, b + 1) := by rw [hy']; ext <;> simp [rot, sub_eq_add_neg]
      have h3 := hS1' (a - 1) b
      have h4 := hS2' (a - 1) b
      rw [sub_add_cancel] at h3 h4
      have e1 : z (a, b) (a, b + 1) = 1 := by rw [hzy]; simp [rot]
      have e2 : z (a - 1, b + 1) (a, b + 1) = 0 := by
        refine hz0 _ _ (e0 ▸ hy'D) ?_
        simp
      rw [e1] at h3
      rw [e2, add_zero] at h4
      rw [e0]
      show S a b = S (a - 1) (b + 1) + 1
      rw [h3, h4]
    · have e0 : y' = (a - 1, b - 1) := by rw [hy']; ext <;> simp [rot, sub_eq_add_neg]
      have h3 := hS1' (a - 1) (b - 1)
      have h4 := hS2' a (b - 1)
      rw [sub_add_cancel, sub_add_cancel] at h3
      rw [sub_add_cancel] at h4
      have e1 : z (a, b - 1) (a, b) = 1 := by
        rw [hzsymm, hzy]; simp [rot, sub_eq_add_neg]
      have e2 : z (a, b) (a + 1, b) = 0 := by
        rw [hzy]; simp [rot]
      rw [e1] at h3
      rw [e2, add_zero] at h4
      rw [e0]
      show S a b = S (a - 1) (b - 1) + 1
      rw [h4, h3]
  rw [h1] at h2
  exact absurd h2 (by generalize S y'.1 y'.2 = c; revert c; decide)

end LJ.Low

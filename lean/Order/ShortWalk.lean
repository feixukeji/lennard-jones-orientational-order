import Order.SquareDomain

noncomputable section
open LJ LJ.Local
namespace Orient.Rec
open Concrete

def shell (lo hi : ℕ) (v : Lattice) := lo ≤ rad v ∧ rad v ≤ hi

private def shellLeg (lo hi d M : ℕ) (v w : Lattice) :=
  ∃ p : ℕ → Lattice, p 0 = v ∧ p M = w ∧ (∀ i, shell lo hi (p i)) ∧
    ∀ i < M, rad (p (i+1) - p i) ≤ d

private lemma shellLeg.reverse {lo hi d M : ℕ} {v w : Lattice}
    (h : shellLeg lo hi d M v w) : shellLeg lo hi d M w v := by
  obtain ⟨p, start, finish, inside, jump⟩ := h
  refine ⟨fun i => p (M-i), by simpa using finish, by simpa using start,
    fun i => inside _, ?_⟩
  intro i h
  have j := jump (M-(i+1)) (by omega)
  rw [show M-(i+1)+1 = M-i by omega] at j
  simp only [rad, Prod.fst_sub, Prod.snd_sub] at j ⊢
  omega

-- Clamp each coordinate at its destination, waiting there for the remaining steps.
private lemma shellLeg.rect {lo hi d M : ℕ} (hd : 0 < d) (span : 2*hi ≤ M*d) {v w : Lattice}
    (le : v ≤ w) (box : ∀ z, v ≤ z → z ≤ w → shell lo hi z) :
    shellLeg lo hi d M v w := by
  let p : ℕ → Lattice := fun i =>
    (min (v.1 + ↑(i*d)) w.1, min (v.2 + ↑(i*d)) w.2)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, min_eq_left le.1, min_eq_left le.2]
  · have a := (box v le_rfl le).2
    have b := (box w le le_rfl).2
    simp only [rad] at a b
    apply Prod.ext <;> simp only [p] <;> omega
  · intro i
    apply box <;> simp only [Prod.le_def, p] at le ⊢ <;> omega
  · intro i _
    have advance : i*d < (i+1)*d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) hd
    have bound : (i+1)*d ≤ i*d+d := (Nat.succ_mul i d).le
    simp only [p, rad, Prod.fst_sub, Prod.snd_sub]
    omega

private lemma corner_legs {lo hi d M : ℕ} (hd : 0 < d) (span : 2*hi ≤ M*d) {v : Lattice}
    (a : shell lo hi v) :
    ∃ u, shellLeg lo hi d M v u ∧ shellLeg lo hi d M u (hi,hi) := by
  simp only [shell, rad] at a
  by_cases h : lo ≤ v.1.natAbs
  · refine ⟨(v.1,hi), shellLeg.rect hd span ?_ ?_, shellLeg.rect hd span ?_ ?_⟩ <;>
      simp only [Prod.le_def, shell, rad] <;> intros <;> omega
  · refine ⟨(hi,v.2), shellLeg.rect hd span ?_ ?_, shellLeg.rect hd span ?_ ?_⟩ <;>
      simp only [Prod.le_def, shell, rad] <;> intros <;> omega

theorem short_walk {lo hi d M : ℕ} (hd : 0 < d) (span : 2*hi ≤ M*d)
    {v w : Lattice} (a : shell lo hi v) (b : shell lo hi w)
    (F : Lattice → ℕ → Prop) (init : F v 0)
    (step : ∀ x y k, k < 8*M → shell lo hi x → shell lo hi y →
      rad (y-x) ≤ d → F x k → F y (k+1)) :
    ∃ k ≤ 8*M, F w k := by
  have walk {x y : Lattice} {k : ℕ} (leg : shellLeg lo hi d M x y)
      (hx : F x k) (room : k+M ≤ 8*M) : F y (k+M) := by
    obtain ⟨p, start, finish, inside, jump⟩ := leg
    have go (i : ℕ) (hi' : i ≤ M) : F (p i) (k+i) := by
      induction i with
      | zero => simpa only [start, Nat.add_zero] using hx
      | succ i ih =>
        exact step _ _ (k+i) (by omega) (inside i) (inside (i+1)) (jump i hi') (ih (by omega))
    simpa only [finish] using go M le_rfl
  obtain ⟨u, vu, uc⟩ := corner_legs hd span a
  obtain ⟨t, wt, tc⟩ := corner_legs hd span b
  have fu := walk vu init (by omega)
  have fc := walk uc fu (by omega)
  have ft := walk tc.reverse fc (by omega)
  exact ⟨_, by omega, walk wt.reverse ft (by omega)⟩

end Orient.Rec

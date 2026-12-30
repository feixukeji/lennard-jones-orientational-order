import Order.CellGrid

noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

private lemma axis_constant {N : ℕ} (P : ZMod N → Prop) (g : ZMod N → ZMod 2)
    (step : ∀ t, P t → P (t+1) → g (t+1) = g t) {a b : ℕ} (h : a ≤ b)
    (inside : ∀ i : ℕ, a ≤ i → i ≤ b → P i) : g b = g a := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have m := inside (i+1) (Nat.le_succ_of_le hi) le_rfl
    rw [Nat.cast_succ] at m ⊢
    exact (step i (inside i hi i.le_succ) m).trans
      (ih fun j hj hji => inside j hj (hji.trans i.le_succ))

private lemma rectangle_constant {N : ℕ} (P : Grid N → Prop) (g : Grid N → ZMod 2)
    (h : ∀ e : Bonds N, P e.1 → P (endpoint e) → g (endpoint e) = g e.1)
    {a b i j : ℕ} (hi : a ≤ i) (hj : b ≤ j)
    (inside : ∀ u v : ℕ, a ≤ u → u ≤ i → b ≤ v → v ≤ j → P (u,v)) :
    g (i,j) = g (a,b) := by
  calc
    g (i,j) = g (a,j) := axis_constant (fun t => P (t,j)) (fun t => g (t,j))
      (fun t => h ((t,j),false)) hi (fun t ht hti => inside t j ht hti hj le_rfl)
    _ = g (a,b) := axis_constant (fun t => P (a,t)) (fun t => g (a,t))
      (fun t => h ((a,t),true)) hj (fun t ht htj => inside a t le_rfl hi ht htj)

theorem block_constant {l : ℕ} {Q : Cell} (g : Board l → ZMod 2)
    (h : ∀ e : Bonds (2^l), blockAt l Q e.1 → blockAt l Q (endpoint e) →
      g (endpoint e) = g e.1) {z w : Board l} (mz : blockAt l Q z) (mw : blockAt l Q w) :
    g z = g w := by
  have corner (p : Board l) (mp : blockAt l Q p) :
      g p = g ((startAt l Q).1, (startAt l Q).2) := by
    obtain ⟨lo, hi, bot, top⟩ := blockAt_iff.mp mp
    have rect := rectangle_constant (blockAt l Q) g h lo bot (by
      intro u v hu hui hv hvj
      rw [blockAt_iff]
      dsimp only
      rw [ZMod.val_natCast_of_lt (hui.trans_lt p.1.val_lt),
        ZMod.val_natCast_of_lt (hvj.trans_lt p.2.val_lt)]
      exact ⟨hu, hui.trans_lt hi, hv, hvj.trans_lt top⟩)
    simpa only [ZMod.natCast_zmod_val, Prod.mk.eta] using rect
  exact (corner z mz).trans (corner w mw).symm

theorem grid_constant {N : ℕ} [NeZero N] (g : Grid N → ZMod 2)
    (h : ∀ e : Bonds N, g (endpoint e) = g e.1) (z w : Grid N) :
    g z = g w := by
  have origin (p : Grid N) : g p = g (0,0) := by
    rcases p with ⟨x,y⟩
    obtain ⟨i,rfl⟩ := ZMod.natCast_zmod_surjective x
    obtain ⟨j,rfl⟩ := ZMod.natCast_zmod_surjective y
    simpa only [Nat.cast_zero] using rectangle_constant (fun _ => True) g (fun e _ _ => h e)
      (Nat.zero_le i) (Nat.zero_le j) (fun _ _ _ _ _ _ => trivial)
  exact (origin z).trans (origin w).symm

end Orient.Rec.Fibre

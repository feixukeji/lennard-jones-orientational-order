import Orient.Swap.Loc.Align

/-! The six positive charts of a fully regular patch. -/
noncomputable section
open LJ LJ.Local Set Orient.Concrete
open scoped Classical
namespace Orient.Swap

variable {a : Params} {p : Period} {X : Cloud} {F G : Patch} {x : Plane} {s : ℕ}
  {m : ℝ} {S : Set Plane}

lemma turn_zero (i : Fin 6) : turn i false 0 = 0 := by simp [turn]

lemma turn_id (w : Lattice) : turn 0 false w = w := by simp [turn,eu]

lemma turn_cancel (i : Fin 6) (w : Lattice) : turn (-i) false (turn i false w) = w := by
  change (turn (-i) false ∘ turn i false) w = w
  rw [turn_turn,neg_add_cancel,turn_id]

lemma star_rotate (y : Fin 6 → Plane) (i : Fin 6) (l lo hi d : ℝ) :
    Concrete.star S l lo hi d x (fun k => y (i+k)) = Concrete.star S l lo hi d x y := by
  have e : range (fun k => y (i+k)) = range y := by
    ext w
    exact ⟨fun ⟨k,h⟩ => ⟨_,h⟩,fun ⟨k,h⟩ => ⟨k-i,by simpa using h⟩⟩
  simp only [Concrete.star,e,← add_assoc i]
  apply congrArg (· * _)
  exact Equiv.prod_comp (Equiv.addLeft i) (fun k =>
    fall lo hi (err l (y k-x)) * fall lo hi (err l (y (k+1)-y k)) *
    rise (1/2) (3/4) (Local.cross (y k-x) (y (k+1)-x)/l^2))

structure FullPatch (a : Params) (m : ℝ) (s : ℕ) (S : Set Plane) (x : Plane) (F : Patch) : Prop where
  root : F 0 = x
  inj : InjOn F ↑(Concrete.ball (4*s+1))
  maps : MapsTo F ↑(Concrete.ball (4*s+1)) S
  stars : ∀ w, hex w ≤ 4*s →
    Concrete.star S m a.τ (2*a.τ) 1.3 (F w) (fun i => F (w+eu i)) = 1

def spun (s : ℕ) (F : Patch) (i : Fin 6) : Patch :=
  fun u => if hex u ≤ 4*s+1 then F (turn i false u) else 0

lemma spun_mem (h : FullPatch a m s S x F) (i : Fin 6) :
    spun s F i ∈ placements S x s := by
  have mem {u} (hu : u ∈ Concrete.ball (4*s+1)) :
      turn i false u ∈ Concrete.ball (4*s+1) :=
    ball_mem.mpr (by rw [turn_hex]; exact ball_mem.mp hu)
  refine ⟨by simp [spun,hex,rad,turn_zero,h.root],?_,?_,fun u hu =>
    ite_eq_right (fun b => hu (ball_mem.mpr b))⟩
  · intro v hv w hw eq
    rw [spun,spun,ite_eq_left (ball_mem.mp hv),ite_eq_left (ball_mem.mp hw)] at eq
    simpa only [turn_cancel] using congrArg (turn (-i) false) (h.inj (mem hv) (mem hw) eq)
  intro v hv
  rw [spun,ite_eq_left (ball_mem.mp hv)]
  exact h.maps (mem hv)

lemma spun_one (h : FullPatch a m s S x F) (i : Fin 6) :
    factor S m a.τ s (spun s F i) = 1 := by
  refine Finset.prod_eq_one fun w hw => ?_
  have e := ball_mem.mp hw
  have eq : (fun k => spun s F i (w+eu k)) = fun k => F (turn i false w+eu (i+k)) := by
    ext1 k
    rw [spun,ite_eq_left (hex_edge e k),turn_add,turn_unit]
  rw [eq,spun,ite_eq_left (e.trans (Nat.le_succ _)),star_rotate (fun k => F (turn i false w+eu k))]
  exact h.stars _ (by rw [turn_hex]; exact e)

lemma spun_first (s : ℕ) (F : Patch) (i : Fin 6) :
    spun s F i (eu 0) = F (eu i) := by
  rw [spun,ite_eq_left (by simp [hex,rad,eu]),turn_unit,add_zero]

lemma spun_inj (h : FullPatch a m s S x F) : Function.Injective (spun s F) := by
  intro i j e
  have mem (k : Fin 6) : eu k ∈ Concrete.ball (4*s+1) := by
    rw [ball_mem]
    fin_cases k <;> simp [hex,rad,eu]
  have eq := congrFun e (eu 0)
  rw [spun_first,spun_first] at eq
  have t := h.inj (mem i) (mem j) eq
  exact (by decide : Function.Injective eu) t

lemma first_determines (sc : SpokeScale (wider a)) (ht : 0 < a.τ)
    (hm : m ∈ Ioc (0:ℝ) (K₀ a)) (sep : separated p a.η X) (hL : a.η ≤ p.L)
    (f : F ∈ placements (support p X) x s) (u : 0 < factor (support p X) m a.τ s F)
    (g : G ∈ placements (support p X) x s) (b : 0 < factor (support p X) m a.τ s G)
    (e : F (eu 0) = G (eu 0)) : F = G := by
  obtain ⟨pg,mg⟩ := chart_step sc ht hm g b
  obtain ⟨pf,mf⟩ := chart_step sc ht hm f u
  have step (w) (hw : w ∈ Concrete.ball (4*s)) (root : F w = G w) (i : Fin 6)
      (edge : F (w+eu i) = G (w+eu i)) : ∀ k, F (w+eu k) = G (w+eu k) :=
    spokes_eq sc (by change 0 < 2*a.τ; positivity) ⟨zero_lt_one.trans_le (K_large a),le_rfl⟩
      pf pg (fun v hv => support_distance sep hL (mf v hv) (mg v hv)) hw root edge
  have base := f.1.trans g.1.symm
  have all := hex_spokes _ step base e
  have next (w) (hw : hex w ≤ 4*s) : ∀ k, F (w+eu k) = G (w+eu k) := by
    cases he : hex w with
    | zero =>
      have eq : w = 0 := by simp [hex,rad] at he; simp [Prod.ext_iff]; omega
      subst w
      exact step _ (ball_mem.mpr hw) base 0 (by simpa)
    | succ n =>
      obtain ⟨k,hk⟩ := hd_step (p := w) (m := n) (by rwa [← hex_hd])
      rw [← hex_hd] at hk
      have back : w+eu (k+3) = w-eu k := by fin_cases k <;> simp [eu,Prod.ext_iff] <;> omega
      exact step w (ball_mem.mpr hw) (all w hw) (k+3) (by rw [back]; exact all _ (by omega))
  ext1 w
  by_cases h : w ∈ Concrete.ball (4*s+1)
  · have le := ball_mem.mp h
    by_cases v : hex w ≤ 4*s
    · exact all _ v
    obtain ⟨k,hk⟩ := hd_step (p := w) (m := 4*s) (by rw [← hex_hd]; omega)
    rw [← hex_hd] at hk
    simpa only [sub_add_cancel] using next _ hk k
  exact (f.2.2.2 _ h).trans (g.2.2.2 _ h).symm

end Orient.Swap

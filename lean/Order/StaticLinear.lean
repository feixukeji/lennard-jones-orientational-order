import Order.RouteCost

noncomputable section
open LJ hiding phi
open LJ.Local Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib
open Concrete

theorem static_linear {b : Record} {p : Period} {y : b.Space} {l u η L R κ Q E : ℝ}
    {f : Fans b p y l} (g : MovingFrame f) (I : Finset (Fin b.free))
    (c : ∀ i : ↥I, AtRoot p b y l u i.val) (d : ∀ i, DiscFrame (c i) f)
    (hl : 0 < l) (hR : 1 ≤ R) (fit : 2*R ≤ 3/5*u) (tw : g.twist = f.rotation g.angle)
    (he : 0 ≤ E) (hq : 0 ≤ Q) (energy : ∀ v, (g.path v).energy ≤ E)
    (delete : 6*(Iᶜ.card:ℝ) ≤ Q*R^2)
    {U : Correction} (h : Regular η L U) (hn : 0 ≤ η) (gap : η < l) (k : ℕ)
    (cost : (∑ z ∈ offsets R, ‖staticCoeff U l k (offsets R) z‖) ≤ κ) :
    |(∑ i : ↥I, ∑ z ∈ offsets R, ⟪staticCoeff U l k (offsets R) z,
        (c i).reference ((d i).axes g.angle 0) z-triPoint l z⟫) -
        l/6*deriv (fun x => phi U (offsets R) k (triPoint x)) l * radialTotal f g.angle| ≤
      32*l*κ*R^3*(E+Q) := by
  choose steps last _ using route_steps
  let bad : Finset (Spoke b) := (I ×ˢ univ)ᶜ
  let v : Lattice → Route b := fun z =>
    ⟨hex z,steps z,bad,bad,staticCoeff U l k (offsets R) z⟩
  have bound (z) (m : z ∈ offsets R) : ((v z).n:ℝ) ≤ 2*R :=
    (route_length z).trans (by linarith [((offsets_iff _ _).mp m).2])
  have stop (z) : (v z).position (v z).n = z := last z
  have miss : (bad.card:ℝ) ≤ Q*R^2 := by
    have e : bad = Iᶜ ×ˢ univ := by ext x; simp [bad]
    rw [e,card_product,card_univ,Fintype.card_fin,Nat.cast_mul,mul_comm]
    exact_mod_cast delete
  have price := path_charge g hl hR he hq energy (offsets R) v cost bound
    (fun _ _ => ⟨miss,miss⟩)
  have paired := paired_lists g I c d hl (by linarith) tw h hn gap k v
    (fun z m => (bound z m).trans fit) (fun z _ => stop z)
    (R := R) (fun _ _ => rfl) (fun _ _ => ⟨compl_compl _,compl_compl _⟩)
  have slope : ∑ z ∈ offsets R, MovingFrame.dilation (v z) =
      deriv (fun x => phi U (offsets R) k (triPoint x)) l := by
    rw [← static_dilation h hn gap (by simp [offsets_iff])]
    refine sum_congr rfl fun z _ => ?_
    change ⟪(v z).coeff,∑ i ∈ range (v z).n, pt (eu ((v z).spoke i))⟫ = _
    rw [Route.sum_steps,stop]
  rw [paired,slope] at price
  exact price

end Orient.Vib

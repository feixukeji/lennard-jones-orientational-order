import Orient.Rec.Fibre.Cover

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

lemma accuracy_tail (w : Window) : ∀ᶠ a in table w, a.η ≤ 1 ∧ a.b ≤ a.η*a.ε/1000 := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with η he
  intro L _ Ct _ ct _
  filter_upwards [after (by decide : 9 < 26) (fun h => (η*(h 5)⁻¹/1000)⁻¹)
    (by intro h i hi y; simp [Function.update_of_ne (show 5 ≠ i by omega)]),
    knobs_large (by decide : 5 < 26) 0] with h hh hp
  have t : 0 < η := he.1
  have e := inv_anti₀ (by positivity : 0 < (η*(h 5)⁻¹/1000)⁻¹) hh.le
  rw [inv_inv] at e
  exact .of_forall fun _ _ _ => ⟨he.2.le,e⟩

structure Precision (r : Run) (j : ℕ) (p : Period) : Prop where
  pos : 0 < prec r.a
  small : prec r.a ≤ 1/1000
  lift : 100*prec r.a ≤ p.L
  grid : 4*prec r.a ≤ 0.1*r.a.ε*r.spacing j
  regular : 10*r.a.b+80000*prec r.a*r.spacing j ≤ 0.1*r.a.ε*r.spacing j

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {B : Book} {γ : ℝ}

lemma precision (R : Ready r j) (hx : r.admissible j p X) (sm : r.a.η < r.spacing j/4)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (he : r.a.η ≤ 1)
    (hb : r.a.b ≤ r.a.η*r.a.ε/1000) : Precision r j p := by
  have hl := spacing_pos hx
  have ht : 10000 ≤ Code.threshold r.a := by unfold Code.threshold; linarith [R.int.1]
  have e : r.a.η*r.a.ε = prec r.a*(10000*Code.threshold r.a) := by
    have : 0 < Code.threshold r.a := by linarith
    rw [prec,div_mul_cancel₀ _ (by positivity)]
  have h : 100000000*prec r.a ≤ r.a.η*r.a.ε := by
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have a := R.valid.2.2.2.2.2.2.2.2.1
  have b := mul_le_mul_of_nonneg_right sm.le a.le
  have u := mul_le_mul_of_nonneg_right he a.le
  have g := mul_le_mul_of_nonneg_left R.int.2.1 R.valid.2.2.1.le
  have t : (1:ℝ) ≤ r.a.M j := by
    by_contra! z
    have m : r.a.M j < 1 := by exact_mod_cast z
    have q := hx.1
    unfold Run.reference at q
    rw [show r.a.M j = 0 by omega,Nat.cast_zero,zero_mul] at q
    exact p.pos.ne' q
  refine ⟨hp,hs,?_,by linarith,?_⟩
  · rw [hx.1]
    linarith [mul_le_mul_of_nonneg_right t hl.le]
  linarith [mul_le_mul_of_nonneg_right (h.trans u) hl.le,mul_pos a hl]

variable {b : Record} {z : b.Space}

lemma shifted_support {x : Plane} (m : x ∈ support p X) (w : Lattice) :
    x-p.shift w ∈ support p X := by
  obtain ⟨u,hu,i,rfl⟩ := mem_iUnion₂.mp m
  exact mem_iUnion₂.mpr ⟨u,hu,i-w,by change p.shift (i-w)+u = p.shift i+u-p.shift w
                                     rw [p.shift_sub]; abel⟩

lemma Linked.endpoint (L : Linked r γ j p X Y b z) (R : Ready r j) (d : Precision r j p)
    {x : Plane} (hm : x ∈ support p X) :
    ‖displacement p b z x‖ ≤ 2*prec r.a ∨
    ∀ y ∈ support p X, near (r.spacing j) x y →
      ‖displacement p b z x-displacement p b z y‖ ≤ 0.1*r.a.ε*r.spacing j := by
  have h := L.pair
  have hd := (p.wrap_spec x).1
  obtain ⟨l,hl⟩ := covering_leaf (show 0 < r.a.deepFactor by linarith [R.int.1]) hd
    (r.a.M j) (fixed r j p X)
  let Q := addr p (p.wrap x) l
  obtain ⟨u,hu,eu⟩ := support_wrap hm
  have a : p.wrap x ∈ X.image Prod.fst := Finset.mem_image.mpr ⟨_,hu,eu⟩
  rcases lt_or_ge (side (r.a.M j) Q) (Code.threshold r.a) with s|s
  · left
    let y := liftAt p (ctr p Q) (p.wrap x)
    have e : p.wrap y = p.wrap x := (lift_spec h.left a _).1
    have m : (Code.round (prec r.a) (y-ctr p Q),y) ∈ candidates r j p X Q := by
      unfold candidates
      dsimp only
      rw [ite_eq_left s]
      refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ a,?_⟩,rfl⟩
      rw [e]; exact addr_idx hd l
    rw [displacement_eq x,← e,← displacement_eq y,displacement,norm_sub_rev]
    exact Pair.small_dist s d.pos m (L.candidate hl m)
  right
  intro y my hn
  obtain ⟨w,hw⟩ := (p.wrap_spec x).2
  have e : y-p.shift w-p.wrap x = y-x := by
    conv_rhs => rw [hw]
    abel
  have t : near (r.spacing j) (p.wrap x) (y-p.shift w) :=
    ⟨sub_ne_zero.mp (by rw [e]; exact sub_ne_zero.mpr hn.1),by rw [e]; exact hn.2⟩
  have m : p.wrap x ∈ support p X := mem_iUnion₂.mpr ⟨_,⟨⟨u,hu,eu⟩,hd⟩,0,by simp⟩
  have ey : p.wrap (y-p.shift w) = p.wrap y := by
    obtain ⟨v,hv⟩ := (p.wrap_spec y).2
    rw [show y-p.shift w = p.wrap y+p.shift (v-w) by rw [p.shift_sub,← add_sub_assoc,← hv],
      p.wrap_shift (p.wrap_spec _).1]
  rw [displacement_eq x,displacement_eq y,← ey,← displacement_eq (y-p.shift w)]
  exact (L.regular_edge R ⟨hl,s⟩ d.small m (inside_addr hd l) (shifted_support my w) t).trans d.regular

lemma Linked.relative (L : Linked r γ j p X Y b z) (R : Ready r j) (d : Precision r j p)
    (mar : StarMargin r.a) (disc : Discrete r j B γ p X b) : b.rel p r.a.ε b.lift z := by
  apply relative_of_edges L.pair.left disc R.valid mar
  intro x mx y my hn
  rcases L.endpoint R d mx with a|a
  · rcases L.endpoint R d my with c|c
    · exact (norm_sub_le _ _).trans (by linarith [d.grid])
    rw [norm_sub_rev]
    exact c _ mx ⟨hn.1.symm,by rw [norm_sub_rev]; exact hn.2⟩
  exact a _ my hn

def RelativeFibre (r : Run) (j : ℕ) (B : Book) :=
  ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    ∀ x ∈ B.piece r γ j p b, b.rel p r.a.ε b.lift x

theorem relative (charts : Charts) : Uniform D fun r B => ∀ j, r.Spaced j → RelativeFibre r j B := by
  intro w
  filter_upwards [discrete w,interior charts w,accuracy_tail w,star_margin w,margins w,
    atlas_ok w,predictions w,fine_enough w one_pos one_pos]
    with a disc int acc mar sm ax pr fine
  intro ha hv hc U hu j sp γ p X hx b z hz
  obtain ⟨Y,hy,eq⟩ := hz
  let r := run a U
  have R : Ready r j := ⟨hv,sp,int,rfl,rfl⟩
  have d := precision R hx (sm.2.2 _ (sp.1 _ le_rfl).1) fine.1 fine.2.1 acc.1 acc.2
  have e : encode r γ j p Y = {b with lift := z} := eq
  have word_eq : word r γ j p X = word r γ j p Y := congrArg Record.word e.symm
  have H : Pair r γ j p X Y :=
    ⟨hx,hy,ax hv r rfl _ _ _ hx,ax hv r rfl _ _ _ hy,pr hv r rfl _ _ _ hx,pr hv r rfl _ _ _ hy,
      congrArg Record.K e.symm,(word_decode (r := r) hx hy ⟨[],by rw [List.append_nil]; exact word_eq⟩).2.2⟩
  have L : Linked r γ j p X Y b z := ⟨H,rfl,e,fun _ _ _ => H.entry_dist d.pos d.small d.lift⟩
  exact L.relative R d mar (disc ha hv hc U hu j sp γ p X hx)

end Orient.Rec.Fibre

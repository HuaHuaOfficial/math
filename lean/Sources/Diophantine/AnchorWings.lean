import DotsAnchorArc

namespace DotsLift.Chord
open Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {a b h e : ℝ} {X Y P Q : Tri ℝ}

theorem rot_aligned (hh : Aligned X Y) : Aligned (rot X) (rot Y) := by
  obtain ⟨u,v,hu,hv,he⟩ := hh
  exact ⟨u,v,hu,hv,congrArg rot he⟩

theorem Cluster.rotated (hc : Cluster h Q) : Cluster h (rot Q) := by
  obtain ⟨hf,hn,hh⟩ := hc
  refine ⟨(rotate_form h Q).trans hf,?_,?_⟩
  · intro h
    exact hn (congrArg (fun T => rot (rot T)) h)
  intro s hs
  have ht : ContinuousAt (rot (R:=ℝ)) Q := by unfold rot;fun_prop
  obtain ⟨X,Y,hx,hy,hr,hs',hF,hG,hne⟩ := hh (rot ⁻¹' s) (ht hs)
  exact ⟨rot X,rot Y,hx,hy,rat_rot hr,rat_rot hs',(rotate_form _ _).trans hF,
    (rotate_form _ _).trans hG,fun h => hne (rot_aligned (rot_aligned h))⟩

theorem point_away (hc : Cluster h Q) (hd : det P ≠ 0) (h₀ : h ≠ 0) (h₁ : h ≠ 1) (h₉ : h ≠ 9) :
    ∃ T, Cluster h T ∧ pol h T P ≠ 0 := by
  rcases choose h Q P h₀ h₁ h₉ hc.1 hc.2.1 hd with ht|ht|ht
  · exact ⟨Q,hc,ht⟩
  · refine ⟨rot (rot Q),hc.rotated.rotated,fun hn => ht ?_⟩
    exact (rotate_pol h Q (rot P)).symm.trans ((rotate_pol h (rot Q) (rot (rot P))).symm.trans hn)
  · exact ⟨rot Q,hc.rotated,fun hn => ht ((rotate_pol h Q (rot (rot P))).symm.trans hn)⟩

theorem c_pol {α : Type*} [TopologicalSpace α] {F G : α → Tri ℝ} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) :
    ContinuousAt (fun t => pol h (F t) (G t)) x := by
  unfold pol dot grad coeff
  fun_prop

theorem c_turn {α : Type*} [TopologicalSpace α] {F G : α → Tri ℝ} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) :
    ContinuousAt (fun t => turn h (F t) (G t)) x := by
  have c₁ := c_pol (h:=h) hF hG
  have c₂ := c_pol (h:=h) hG hF
  unfold turn mix
  fun_prop

theorem c_raw {α : Type*} [TopologicalSpace α] {F G H : α → Tri ℝ} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) (hH : ContinuousAt H x) :
    ContinuousAt (fun t => raw h (F t) (G t) (H t)) x := c_turn hF (c_turn hG hH)

theorem c_sum {α : Type*} [TopologicalSpace α] {F : α → Tri ℝ} {x : α}
    (hF : ContinuousAt F x) : ContinuousAt (fun t => sum (F t)) x := by unfold sum;fun_prop

theorem c_move {α : Type*} [TopologicalSpace α] {F G H : α → Tri ℝ} {x : α}
    (hF : ContinuousAt F x) (hG : ContinuousAt G x) (hH : ContinuousAt H x)
    (hne : sum (raw h (F x) (G x) (H x)) ≠ 0) :
    ContinuousAt (fun t => move h a (F t) (G t) (H t)) x := by
  have c₁ := c_raw (h:=h) hF hG hH
  have c₂ := c_sum c₁
  have c₃ : ContinuousAt (fun t => a / sum (raw h (F t) (G t) (H t))) x :=
    continuousAt_const.div c₂ hne
  unfold move normalized scale
  fun_prop

def ValidArc (a b e : ℝ) (X Y : Tri ℝ) (z : ℝ) :=
  let R := arc a b e z
  let U := move (a*b) a X Y R
  live a b z ∧ Bright R ∧ pol (a*b) X R ≠ 0 ∧ pol (a*b) Y R ≠ 0 ∧
    sum (raw (a*b) X Y R) ≠ 0 ∧ (sum U = a → form (a*b) U = 0 → arc a b e U.2.2 = U)

theorem arc_neighborhood (hp : Bright P) (hA : sum P = a) (hB : recsum P = b)
    (hQ : form (a*b) Q = 0) (hpol : pol (a*b) Q P ≠ 0)
    (he : e^2 = 1) (hs : 0 < e*(P.1-P.2.1)) :
    ∃ S ∈ 𝓝 (Q,Q), ∃ l r : ℝ, P.2.2 ∈ Ioo l r ∧
      ∀ k ∈ S, ∀ z ∈ Ioo l r, ValidArc a b e k.1 k.2 z := by
  have hv := at_live hp hA hB (fun h => by rw [h,sub_self,mul_zero] at hs;exact lt_irrefl _ hs)
  have h₀ := arc_sep hp hA hB he hs
  have ha : a ≠ 0 := by
    obtain ⟨h1,h2,h3⟩ := hp
    rw [←hA,sum];positivity
  have hm := move_same hQ hpol hA ha
  let V := (Tri ℝ × Tri ℝ) × ℝ
  let u : V := ((Q,Q),P.2.2)
  let R := fun v : V => arc a b e v.2
  let p := fun v : V => v.1.1
  let q := fun v : V => v.1.2
  have hr : R u = P := h₀
  have hc : ContinuousAt R u := by
    exact ContinuousAt.comp' (f:=fun v : V => v.2) (g:=arc a b e) (x:=u)
      (continuous_arc (e:=e) hv) continuousAt_snd
  have hc1 : ContinuousAt p u := continuousAt_fst.fst
  have hc2 : ContinuousAt q u := continuousAt_fst.snd
  have hn : sum (raw (a*b) (p u) (q u) (R u)) ≠ 0 := by rw [hr];exact hm.1
  have h₁ : pol (a*b) (p u) (R u) ≠ 0 := by rw [hr];exact hpol
  have h₂ : pol (a*b) (q u) (R u) ≠ 0 := by rw [hr];exact hpol
  have c₀ : Tendsto R (𝓝 u) (𝓝 P) := by
    have ht := hc.tendsto
    rw [hr] at ht
    exact ht
  have c₃ : Tendsto (fun v => move (a*b) a (p v) (q v) (R v)) (𝓝 u) (𝓝 P) := by
    have cm := (c_move (a:=a) hc1 hc2 hc hn).tendsto
    rw [hr,show p u = Q from rfl, show q u = Q from rfl,hm.2] at cm
    exact cm
  have hgood : ∀ᶠ v in 𝓝 u, ValidArc a b e (p v) (q v) v.2 := by
    have hL : ∀ᶠ v in 𝓝 u, live a b (v : V).2 := (continuousAt_snd (p:=u)).eventually (live_around hv)
    filter_upwards [hL,c₀.eventually (bright_around hp),
      (c_pol (h:=a*b) hc1 hc).eventually_ne h₁,(c_pol (h:=a*b) hc2 hc).eventually_ne h₂,
      (c_sum (c_raw (h:=a*b) hc1 hc2 hc)).eventually_ne hn,
      c₃.eventually (local_section (a:=a) (b:=b) hp he hs)] with v h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨S,hS,I,hI,hi⟩ := mem_nhds_prod_iff.mp (show {v : V | ValidArc a b e (p v) (q v) v.2}
      ∈ 𝓝 ((Q,Q),P.2.2) from hgood)
  obtain ⟨l,r,h₃,h₄⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  exact ⟨S,hS,l,r,h₃,fun k hk z hz => hi (show (k,z) ∈ S ×ˢ I from ⟨hk,h₄ hz⟩)⟩

theorem local_cross {l r : ℝ}
    (hgood : ∀ z ∈ Ioo l r, ValidArc a b e X Y z)
    (hx : form (a*b) X = 0) (hy : form (a*b) Y = 0)
    (hxy : ¬Aligned X Y) (ha : a ≠ 0) (he : e^2 = 1) (hh : 9 < a*b)
    (hP : arc a b e P.2.2 = P) (hP' : P.2.2 ∈ Ioo l r)
    (hV : (move (a*b) a Y X P).2.2 ∈ Ioo l r)
    (hV' : arc a b e (move (a*b) a Y X P).2.2 = move (a*b) a Y X P)
    (hinv : move (a*b) a X Y (move (a*b) a Y X P) = P) :
    (move (a*b) a X Y P).2.2 < P.2.2 ∧ P.2.2 < (move (a*b) a Y X P).2.2 ∨
      (move (a*b) a Y X P).2.2 < P.2.2 ∧ P.2.2 < (move (a*b) a X Y P).2.2 := by
  let F : ℝ → ℝ := fun t => (move (a*b) a X Y (arc a b e t)).2.2
  have hc : ContinuousOn F (Ioo l r) := by
    intro t ht
    obtain ⟨hl,_,_,_,hn,_⟩ := hgood t ht
    have hp : ContinuousAt (fun u => move (a*b) a X Y (arc a b e u)) t :=
      c_move (a:=a) (h:=a*b) (continuousAt_const (y:=X)) (continuousAt_const (y:=Y))
        (continuous_arc hl) hn
    exact hp.snd.snd.continuousWithinAt
  have hn : ∀ z ∈ Ioo l r, F z ≠ z := by
    intro t ht hf
    obtain ⟨hl,hb,h1,h2,hn,hi⟩ := hgood t ht
    have hg := arc_on hl he
    have hnz : arc a b e t ≠ 0 := by
      intro hz
      exact hb.1.ne' (congrArg Prod.fst hz)
    have hs := smooth (a*b) _ (by linarith) (by linarith) (by linarith) hg hnz
    have hA := hi (move_sum hn) (move_ok hx hy hg)
    change arc a b e (F t) = _ at hA
    rw [hf] at hA
    exact move_ne hb.1.ne' hs hg hx hy h1 h2 hxy ha hn hA.symm
  have hi : F (move (a*b) a Y X P).2.2 = P.2.2 := by dsimp only [F];rw [hV',hinv]
  have heq := opposes hP' hV hc hi hn
  dsimp only [F] at heq
  rwa [hP] at heq

def Good (a b : ℝ) (s : Set (Tri ℝ)) (P : Tri ℝ) : Prop :=
  P ∈ s ∧ Bright P ∧ Rational P ∧ sum P = a ∧ recsum P = b

def Wings (a b : ℝ) (P : Tri ℝ) : Prop :=
  ∀ s ∈ 𝓝 P, ∃ U V : Tri ℝ, Good a b s U ∧ Good a b s V ∧ U.2.2 < P.2.2 ∧ P.2.2 < V.2.2

theorem swing {α β : ℚ} (hP : Bright P) (hr : Rational P)
    (ha : sum P = (α:ℝ)) (hb : recsum P = (β:ℝ))
    (hc : Cluster ((α:ℝ)*β) Q) (hpol : pol ((α:ℝ)*β) Q P ≠ 0)
    (he : e^2=1) (he' : 0 < e*(P.1-P.2.1)) (hh : 9 < (α:ℝ)*β) :
    Wings α β P := by
  intro s hs
  have hn : (α:ℝ) ≠ 0 := by
    obtain ⟨hx,hy,hz⟩ := hP
    rw [←ha,sum]; positivity
  have hf := recsum_form hP ha hb
  obtain ⟨S,hS,l,r,hz,hgood⟩ := arc_neighborhood hP ha hb hc.1 hpol he he'
  let H : ℝ := (α:ℝ)*β
  let n := (Q,Q)
  let f : Tri ℝ × Tri ℝ → Tri ℝ := fun k => move H α k.1 k.2 P
  let g : Tri ℝ × Tri ℝ → Tri ℝ := fun k => move H α k.2 k.1 P
  have hm := move_same hc.1 hpol ha hn
  have hU : Tendsto f (𝓝 n) (𝓝 P) := by
    have hh' : ContinuousAt f n := c_move (h:=H) (a:=α) continuousAt_fst continuousAt_snd
      (continuousAt_const (y:=P)) hm.1
    have ht := hh'.tendsto
    rw [show f n = P from hm.2] at ht
    exact ht
  have hV : Tendsto g (𝓝 n) (𝓝 P) := by
    have hh' : ContinuousAt g n := c_move (h:=H) (a:=α) continuousAt_snd continuousAt_fst
      (continuousAt_const (y:=P)) hm.1
    have ht := hh'.tendsto
    rw [show g n = P from hm.2] at ht
    exact ht
  have h₁ : ContinuousAt (fun k => sum (raw H k.1 k.2 P)) n :=
    c_sum (c_raw continuousAt_fst continuousAt_snd (continuousAt_const (y:=P)))
  have h₂ : ContinuousAt (fun k => sum (raw H k.2 k.1 P)) n :=
    c_sum (c_raw continuousAt_snd continuousAt_fst (continuousAt_const (y:=P)))
  have h₃ : ContinuousAt (fun k => pol H k.1 P) n :=
    c_pol continuousAt_fst (continuousAt_const (y:=P))
  have h₄ : ContinuousAt (fun k => pol H k.2 (turn H k.1 P)) n :=
    c_pol continuousAt_snd (c_turn continuousAt_fst (continuousAt_const (y:=P)))
  have h₅ : pol H Q (turn H Q P) ≠ 0 := by
    rw [left_pol _ _ _ hc.1]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hpol)
  have hz' : ∀ᶠ T : Tri ℝ in 𝓝 P, T.2.2 ∈ Ioo l r :=
    (continuousAt_snd (p:=P)).snd.eventually (Ioo_mem_nhds hz.1 hz.2)
  let ready := fun k : Tri ℝ × Tri ℝ =>
    k ∈ S ∧ f k ∈ s ∧ g k ∈ s ∧ Bright (f k) ∧ Bright (g k) ∧
    sum (raw H k.1 k.2 P) ≠ 0 ∧ sum (raw H k.2 k.1 P) ≠ 0 ∧
    pol H k.1 P ≠ 0 ∧ pol H k.2 (turn H k.1 P) ≠ 0 ∧ (g k).2.2 ∈ Ioo l r ∧
    (sum (g k) = α → form H (g k) = 0 → arc α β e (g k).2.2 = g k)
  have hrdy : ∀ᶠ k in 𝓝 n, ready k := by
    filter_upwards [hS,hU hs,hV hs,hU.eventually (bright_around hP),
      hV.eventually (bright_around hP),h₁.eventually_ne hm.1,h₂.eventually_ne hm.1,
      h₃.eventually_ne hpol,h₄.eventually_ne h₅,hV.eventually hz',
      hV.eventually (local_section (a:=α) (b:=β) hP he he')] with k u v w i j d l' m t l'' q
    exact ⟨u,v,w,i,j,d,l',m,t,l'',q⟩
  obtain ⟨s₁,hs₁,s₂,hs₂,hsub⟩ := mem_nhds_prod_iff.mp (show {k | ready k} ∈ 𝓝 (Q,Q) from hrdy)
  obtain ⟨U,V,hu,hv,ru,rv,fu,fv,huv⟩ := hc.2.2 _ (inter_mem hs₁ hs₂)
  obtain ⟨hk,hfs,hgs,hfb,hgb,hfn,hgn,hpq,hqp,hι,hγ⟩ :=
    (show ready (U,V) from hsub (show (U,V) ∈ s₁ ×ˢ s₂ from ⟨hu.1,hv.2⟩))
  have hfm := move_sum (a:=α) hfn
  have hgm := move_sum (a:=α) hgn
  have hfo := move_ok (a:=α) fu fv hf
  have hgo := move_ok (a:=α) fv fu hf
  have a₁ : Good α β s (f (U,V)) := ⟨hfs,hfb,by simpa only [f,H,Rat.cast_mul] using (move_rat (α*β) α ru rv hr),hfm,form_recsum hfb hfm hfo⟩
  have a₂ : Good α β s (g (U,V)) := ⟨hgs,hgb,by simpa only [g,H,Rat.cast_mul] using (move_rat (α*β) α rv ru hr),hgm,form_recsum hgb hgm hgo⟩
  have hi := move_inverse fu fv hpq hqp ha hn hgn
  rcases local_cross (hgood (U,V) hk) fu fv huv hn he hh (arc_sep hP ha hb he he') hz
    hι (hγ hgm hgo) hi with h|h
  · exact ⟨_,_,a₁,a₂,h⟩
  · exact ⟨_,_,a₂,a₁,h⟩

#print axioms point_away
#print axioms arc_neighborhood
#print axioms local_cross
#print axioms swing
end
end DotsLift.Chord
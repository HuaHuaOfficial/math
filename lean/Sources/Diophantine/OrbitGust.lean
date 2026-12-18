import DotsOrbitBelt

namespace DotsLift.Chord.Live
open DotsLift.Binary Filter Topology Set
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

variable {a b h e : ℝ} {X Y P Q : Tri ℝ} {T Z : Tri K} {d f : ℤ}

def flaps (α β : ℚ) (d f : ℤ) (P : Tri ℝ) : Prop :=
  ∀ s ∈ 𝓝 P, ∃ X Y : Tri ℝ, X ∈ s ∧ Y ∈ s ∧
    X ∈ closure (layer α β d f) ∧ Y ∈ closure (layer α β d f) ∧
    X.2.2 < P.2.2 ∧ P.2.2 < Y.2.2

theorem gust {α β : ℚ} (hP : Bright P) (hZ : Twin α β d f P Z)
    (ha : sum P = (α:ℝ)) (hb : recsum P = (β:ℝ))
    (hc : Joint ((α:ℝ)*β) Q T) (hpol : pol ((α:ℝ)*β) Q P ≠ 0)
    (ht : form ((α:K)*β) T = 0) (hp : pol ((α:K)*β) T Z ≠ 0)
    (he : e^2=1) (he' : 0 < e*(P.1-P.2.1)) (hh : 9 < (α:ℝ)*β) :
    flaps α β d f P := by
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
  have hn' : (α:K) ≠ 0 := by exact_mod_cast (show α ≠ 0 from by exact_mod_cast hn)
  obtain ⟨w,hw,t,ht',Hloc⟩ := hZ.belt ht hp hn'
  obtain ⟨U,V,L,M,hu,hv,hl,hM,ru,rv,fu,fv,huv⟩ := hc.2.2 _ (inter_mem hs₁ hs₂) w hw
  obtain ⟨hk,hfs,hgs,hfb,hgb,hfn,hgn,hpq,hqp,hι,hγ⟩ :=
    (show ready (U,V) from hsub (show (U,V) ∈ s₁ ×ˢ s₂ from ⟨hu.1,hv.2⟩))
  have hfm := move_sum (a:=α) hfn
  have hgm := move_sum (a:=α) hgn
  have hfo := move_ok (a:=α) fu fv hf
  have hgo := move_ok (a:=α) fv fu hf
  have a₁ := hZ.transport ru rv fu fv ht' (Hloc L hl M hM) hfb hfn
  have a₂ := hZ.transport rv ru fv fu ht' (Hloc M hM L hl) hgb hgn
  have hi := move_inverse fu fv hpq hqp ha hn hgn
  rcases local_cross (hgood (U,V) hk) fu fv huv hn he hh (arc_sep hP ha hb he he') hz
    hι (hγ hgm hgo) hi with h|h
  · exact ⟨_,_,hfs,hgs,a₁,a₂,h⟩
  · exact ⟨_,_,hgs,hfs,a₂,a₁,h⟩

theorem strong_flaps {α β : ℚ} (hP : Bright P) (hD : det P ≠ 0)
    (ha : sum P = (α:ℝ)) (hb : recsum P = (β:ℝ))
    (hZ : P ∈ closure (layer α β d f)) (hc : Joint ((α:ℝ)*β) Q tip0)
    (he : e^2=1) (he' : 0 < e*(P.1-P.2.1)) (hh : 9 < (α:ℝ)*β) :
    flaps α β d f P := by
  obtain ⟨Z,hZ⟩ := twin hZ
  have ha' : (α:ℝ) ≠ 0 := by
    obtain ⟨hx,hy,hz⟩ := hP
    rw [←ha,sum]
    positivity
  have hk : α*β ≠ 1 := by exact_mod_cast (show (α:ℝ)*β ≠ 1 from by linarith)
  obtain ⟨w₁,w₂,w₃⟩ := hZ.poles (by exact_mod_cast (show α ≠ 0 from by exact_mod_cast ha'))
    (by exact_mod_cast hk)
  have ht : form ((α:K)*β) tip0 = 0 := by simp [form,tip0,sum,dual]
  have ht' := (rotate_form _ _).trans ht
  have ht'' := (rotate_form _ _).trans ht'
  let h : ℝ := (α:ℝ)*β
  have h₀ : h ≠ 0 := by dsimp [h];linarith
  have h₁ : h ≠ 1 := by dsimp [h];linarith
  have h₉ : h ≠ 9 := by dsimp [h];linarith
  rcases choose h Q P h₀ h₁ h₉ hc.1 hc.2.1 hD with u|u|u
  · exact gust hP hZ ha hb hc u ht w₁ he he' hh
  · refine gust hP hZ ha hb hc.rotate.rotate (fun t => u ?_) ht'' w₃ he he' hh
    exact (rotate_pol h Q (rot P)).symm.trans ((rotate_pol h (rot Q) (rot (rot P))).symm.trans t)
  · refine gust hP hZ ha hb hc.rotate (fun t => u ?_) ht' w₂ he he' hh
    exact (rotate_pol h Q (rot (rot P))).symm.trans t

#print axioms gust
#print axioms strong_flaps
end
end DotsLift.Chord.Live
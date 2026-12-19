import ReciprocalSums.GaloisActions.CrossGQuiet

/-! Integral Weil products and coboundary removal on one and the same split curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.DescentCohomology.Braid (Motion combine subPlace)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.Descent ReciprocalSums.WeilPairing.Unramified
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups Filter MulAction Finset
open ReciprocalSums.WeilPairing (Symbols)
open scoped Classical Topology Pointwise

variable {K:Type} [Field K] [CharZero K] {α β:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ} {X Y:Γ K→I→Geom α β} {x y z:I→Geom α β}
open Braid (dot light slip)
namespace Braid
lemma light.add (hx:light e x) (hy:light e y):light e (x+y):=by
  intro j
  rw [Pi.add_apply,nsmul_add,hx j,hy j,zero_add]

lemma light.sub (hx:light e x) (hy:light e y):light e (x-y):=by
  intro j
  rw [Pi.sub_apply,nsmul_sub,hx j,hy j,sub_self]

lemma light.dot (hx:light e x) (b:Γ K→I) (g:Γ K):light e (Braid.dot b g x):=
  fun _=>actuated g (hx _)

lemma dot_mul (hb:Motion H b) {g f:Γ K} (hg:g∈H) (hf:f∈H) (x:I→Geom α β):
    dot b (g*f) x=dot b g (dot b f x):=by
  funext j
  simp only [dot,hb.plus g hg f hf,G5.CTSk.act_mul,add_assoc]

lemma dot_sub (b:Γ K→I) (g:Γ K) (x y:I→Geom α β):
    dot b g (x-y)=dot b g x-dot b g y:=by
  funext j
  exact map_sub (G5.CTSk.actHom (stable α β) g) _ _

end Braid
open Braid (dot_mul dot_sub)
lemma Thread.bright (hx:Thread H b e X) {g:Γ K} (hg:g∈H):light e (X g):=hx.apt g hg

lemma Thread.step (hx:Thread H b e X) {g f:Γ K} (hg:g∈H) (hf:f∈H):
    X (g*f)=dot b g (X f)+X g:=funext (hx.law _ hg _ hf)

namespace Braid
lemma slipped (hb:Motion H b) (hx:light e x):Thread H b e (slip b x):=by
  refine ⟨fun g _=> (hx.dot b g).sub hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hb.near g,loc_move (x (j+b g)) g] with v hv h
    change G5.CTSk.act (stable α β) v (x (j+b v))-x j=G5.CTSk.act (stable α β) g (x (j+b g))-x j
    rw [hv,h]
  have he:slip b x (g*f)=dot b g (slip b x f)+slip b x g:=by
    unfold slip
    rw [dot_mul hb hg hf,dot_sub]
    abel
  exact congrFun he

end Braid
lemma Thread.minus (hx:Thread H b e X) (hy:Thread H b e Y):Thread H b e (X-Y):=by
  refine ⟨fun g hg=>(hx.bright hg).sub (hy.bright hg),fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hx.near j g,hy.near j g] with v hv hw
    exact congrArg₂ (·-·) hv hw
  have h:(X-Y) (g*f)=dot b g ((X-Y) f)+(X-Y) g:=by
    simp only [Pi.sub_apply,hx.step hg hf,hy.step hg hf,dot_sub]
    abel
  exact congrFun h

variable [Fintype I]
namespace Braid
lemma dot_near (hb:Motion H b) (x:I→Geom α β):Loc (fun g=>dot b g x):=by
  intro g
  filter_upwards [hb.near g,eventually_all.mpr (fun j:I=>
    loc_move (x (j+b g)) g)] with v hv h
  funext j
  rw [dot,dot,hv,h]

end Braid
lemma Thread.local_row (hx:Thread H b e X): Loc X:=fun g=>
  (eventually_all.mpr (fun j=>hx.near j g)).mono fun _ h=>funext h

namespace Braid
variable (hα:α≠0) (hm:β≠0) (hl:α≠β)
def silk (e:ℕ) (x y:I→Geom α β):=∏j,pairing hα hm hl e (x j) (y j)

lemma silk_left (hx:light e x) (hy:light e y) (hz:light e z):
    silk hα hm hl e (x+y) z=silk hα hm hl e x z*silk hα hm hl e y z:=by
  unfold silk
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_left hα hm hl (hx j) (hy j) (hz j)

lemma silk_right (hx:light e x) (hy:light e y) (hz:light e z):
    silk hα hm hl e x (y+z)=silk hα hm hl e x y*silk hα hm hl e x z:=by
  unfold silk
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_right hα hm hl (hx j) (hy j) (hz j)

lemma silk_root (hx:light e x) (hy:light e y):
    (silk hα hm hl e x y)^(2^e:ℕ)=1:=by
  rw [silk,←prod_pow]
  exact prod_eq_one fun j _=>Triad.root hα hm hl (hx j) (hy j)

lemma silk_map (b:Γ K→I) (g:Γ K) (e:ℕ) (x y:I→Geom α β):
    actU g (silk hα hm hl e x y)=silk hα hm hl e (dot b g x) (dot b g y):=by
  unfold silk
  rw [←Equiv.prod_comp (Equiv.addRight (b g))
    (fun j=>pairing hα hm hl e (x j) (y j)),map_prod]
  exact prod_congr rfl fun j _=>equivariant hα hm hl g e _ _

lemma weave_left (hy:Thread H b e Y) (hx:light e x):
    Split H (2^e) (braid hα hm hl b e (slip b x) Y):=by
  refine ⟨fun g=>silk hα hm hl e x (Y g),fun g=>?_,fun g hg=>
    ⟨silk_root hα hm hl hx (hy.bright hg),fun f hf=>?_⟩⟩
  · exact (hy.local_row g).mono fun _ h=>congrArg (silk hα hm hl e x) h
  change silk hα hm hl e (dot b g x-x) (dot b g (Y f))=
    silk hα hm hl e x (Y g)*actU g (silk hα hm hl e x (Y f))/silk hα hm hl e x (Y (g*f))
  have hd:=(hy.bright hf).dot b g
  rw [silk_map hα hm hl b,hy.step hg hf,silk_right hα hm hl hx hd (hy.bright hg)]
  have he:=silk_left hα hm hl ((hx.dot b g).sub hx) hx hd
  rw [sub_add_cancel] at he
  rw [he,mul_left_comm,mul_comm (silk hα hm hl e x (Y g)),mul_div_cancel_right]

lemma weave_right (hx:Thread H b e X) (hb:Motion H b) (hy:light e y):
    Split H (2^e) (braid hα hm hl b e X (slip b y)):=by
  refine ⟨fun g=>(silk hα hm hl e (X g) (dot b g y))⁻¹,fun g=>?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · filter_upwards [hx.local_row g,dot_near hb y g] with v hv hw
    rw [hv,hw]
  · rw [inv_pow,silk_root hα hm hl (hx.bright hg) (hy.dot b g),inv_one]
  change silk hα hm hl e (X g) (dot b g (dot b f y-y))=
    (silk hα hm hl e (X g) (dot b g y))⁻¹*actU g (silk hα hm hl e (X f) (dot b f y))⁻¹/
      (silk hα hm hl e (X (g*f)) (dot b (g*f) y))⁻¹
  have hd:=(hy.dot b f).dot b g
  rw [dot_sub,map_inv,silk_map hα hm hl b,hx.step hg hf,dot_mul hb hg hf,
    silk_left hα hm hl ((hx.bright hf).dot b g) (hx.bright hg) hd]
  have he:=silk_right hα hm hl (hx.bright hg) (hd.sub (hy.dot b g)) (hy.dot b g)
  rw [sub_add_cancel] at he
  rw [he,div_inv_eq_mul,mul_assoc,inv_mul_cancel_left,←mul_assoc,
    mul_comm (_⁻¹),mul_assoc,inv_mul_cancel,mul_one]

theorem left_total (hy:Thread H b e Y) (hx:light e x)
    (he:∀g∈H,X g=slip b x g):Split H (2^e) (braid hα hm hl b e X Y):=by
  obtain ⟨p,hp,hp'⟩:=weave_left hα hm hl hy hx
  refine ⟨p,hp,fun g hg=>⟨(hp' _ hg).1,fun f hf=>?_⟩⟩
  change silk hα hm hl e (X g) (dot b g (Y f))=_
  rw [he g hg]
  exact (hp' _ hg).2 f hf

theorem left_pay (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:light e x) (hs:Split H (2^e) (braid hα hm hl b e (X-slip b x) Y)):
    Split H (2^e) (braid hα hm hl b e X Y):=by
  apply ReciprocalSums.DescentCohomology.Braid.combine hs (weave_left hα hm hl hy h)
  intro g hg f hf
  have he:=silk_left hα hm hl ((hx.minus (slipped hb h)).bright hg)
    ((slipped hb h).bright hg) ((hy.bright hf).dot b g)
  rw [Pi.sub_apply,sub_add_cancel] at he
  exact he

theorem right_pay (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:light e y) (hs:Split H (2^e) (braid hα hm hl b e X (Y-slip b y))):
    Split H (2^e) (braid hα hm hl b e X Y):=by
  apply ReciprocalSums.DescentCohomology.Braid.combine hs (weave_right hα hm hl hx hb h)
  intro g hg f hf
  have he:=silk_right hα hm hl (hx.bright hg)
    (((hy.minus (slipped hb h)).bright hf).dot b g) (((slipped hb h).bright hf).dot b g)
  rw [Pi.sub_apply,dot_sub,sub_add_cancel,←dot_sub] at he
  exact he

theorem flat_at (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom α β) {g:Γ K}
    (hx:X g=0) (hy:Y g=0) (f:Γ K):
    braid hα hm hl b e X Y g f=1 ∧ braid hα hm hl b e X Y f g=1:=by
  constructor
  · apply prod_eq_one
    intro j _
    rw [line,hx,Pi.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  apply prod_eq_one
  intro j _
  rw [line,hy,Pi.zero_apply,G5.CTSk.act_zero,pairing,Symbols.at_null]
  rfl

theorem clean (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    {R:Set (Γ K)} (hX:paid H b e X R) (hY:paid H b e Y R)
    (hfree:∀c:Γ K→Γ K→(Ω K)ˣ,Cycle H (2^e) c→
      (∀g∈H,g∈R→∀f∈H,c g f=1 ∧ c f g=1)→Split H (2^e) c) :
    Split H (2^e) (braid hα hm hl b e X Y):=by
  obtain ⟨x,hlx,h₁⟩:=hX
  obtain ⟨y,hly,h₂⟩:=hY
  apply left_pay hα hm hl hb hx hy hlx
  have hx':=hx.minus (slipped hb hlx)
  apply right_pay hα hm hl hb hx' hy hly
  refine hfree _ (braid_cycle hα hm hl hb hx' (hy.minus (slipped hb hly))) ?_
  intro g hg h f _
  exact flat_at hα hm hl b e _ _ (g:=g)
    (by rw [Pi.sub_apply,h₁ g hg h,sub_self]) (by rw [Pi.sub_apply,h₂ g hg h,sub_self]) f
theorem balance (hx:light e x) (hy:light e y) (i:ℕ):
    silk hα hm hl e ((2:ℕ)^i • x) y=silk hα hm hl e x ((2:ℕ)^i • y):=by
  induction i with
  | zero => rw [pow_zero,one_smul,one_smul]
  | succ i ih =>
    rw [pow_succ',mul_smul,mul_smul,two_smul,two_smul,
      silk_left hα hm hl (hx.times _) (hx.times _) hy,
      silk_right hα hm hl hx (hy.times _) (hy.times _),ih]

theorem trade {a c:ℕ}
    (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:Split H (2^e) (braid hα hm hl b e ((2:ℕ)^a • X) ((2:ℕ)^c • Y))):
    Split H (2^e) (braid hα hm hl b e ((2:ℕ)^(a+c) • X) Y):=by
  obtain ⟨f,hf,h⟩:=h
  refine ⟨f,hf,fun g hg=>⟨(h _ hg).1,fun w hw=>?_⟩⟩
  refine Eq.trans ?_ ((h _ hg).2 w hw)
  change silk hα hm hl e ((2:ℕ)^(a+c) • X g) (dot b g (Y w))=
    silk hα hm hl e ((2:ℕ)^a • X g) (dot b g ((2:ℕ)^c • Y w))
  rw [pow_add,mul_comm,mul_smul,dot_times,
    balance hα hm hl ((hx.bright hg).times _) ((hy.bright hw).dot b g)]

end Braid
end ReciprocalSums.CrossPrime.Triad
end

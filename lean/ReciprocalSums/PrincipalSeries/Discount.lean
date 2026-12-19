import ReciprocalSums.PrincipalSeries.Release
import ReciprocalSums.LocalConditions.Chord

/-! Ordinary-place payment when the other Kummer class descends through
a *proper* quotient. Keep the high-rank tag on the original clock. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM ReciprocalSums.DescentCohomology.Pass
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {R W:Type} [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {m:k} {e:ℕ} {J I J':Type} [AddCommGroup I] [Fintype J] [Fintype J']
    {a:I→R} {a':I→W} {s t:G→I}
    (M:Dial J R) (N:Dial J' W)
    (hm:m≠0) (hl:m≠1)

def carry (P:R→+*W) : Tangent W m e →+ Tangent R m e :=
  AddMonoidHom.mk' (fun f=>f.comp P.toAddMonoidHom) (fun _ _=>AddMonoidHom.ext fun _=>rfl)

theorem carry_inj {P:R→+*W} (hs:Function.Surjective P) :
    Function.Injective (carry (m:=m) (e:=e) P) := by
  intro f g he
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩:=hs x
  exact congrArg (fun h:Tangent R m e=>h x) he

theorem carry_spin {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (f:Tangent W m e) (g:G) :
    carry P (spin a' t m e g f) = spin a t m e g (carry P f) := by
  apply AddMonoidHom.ext
  intro x
  change spin a' t m e g f (P x) = _
  rw [spin_at,spin_at]
  change _ = vectors m e g (f (P (a (t g)*x)))
  rw [map_mul P,hP]

theorem carry_exact {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (ht:Hand t) {Y:G→Tangent W m e}
    (hY:Exact (rotor hm hl ha' ht) Y) :
    Exact (rotor hm hl ha ht) (carry P ∘ Y) := by
  obtain ⟨v,hv⟩:=hY
  refine ⟨carry P v, fun g=>?_⟩
  change carry P (Y g) = spin a t m e g (carry P v)-carry P v
  rw [hv]
  change carry P (spin a' t m e g v-v)=_
  rw [map_sub,carry_spin hP]

theorem scaled_spin (x:W) (f:Tangent W m e) (g:G) :
    pre x (spin a' t m e g f) = spin a' t m e g (pre x f) := by
  apply AddMonoidHom.ext
  intro y
  change vectors m e g (f (a' (t g)*(x*y)))=vectors m e g (f (x*(a' (t g)*y)))
  rw [mul_left_comm]

theorem scaled_exact (x:R) (ha:Wave e a) (ht:Hand t) {Y:G→Tangent R m e}
    (hY:Exact (rotor hm hl ha ht) Y) :
    Exact (rotor hm hl ha ht) (pre x ∘ Y) := by
  obtain ⟨v,hv⟩:=hY
  refine ⟨pre x v, fun g=>?_⟩
  change pre x (Y g) = spin a t m e g (pre x v)-pre x v
  rw [hv]
  change pre x (spin a t m e g v-v)=_
  rw [map_sub,scaled_spin]

def stages (Y:G→Tangent W m e) : W →+ (G→Tangent W m e) :=
  AddMonoidHom.mk' (fun x=>pre x ∘ Y) (by
    intro x y
    funext g
    apply AddMonoidHom.ext
    intro t
    change Y g ((x+y)*t) = Y g (x*t)+Y g (y*t)
    rw [add_mul,map_add])

theorem One_stages (ha':Wave e a') (ht:Hand t) {Y:G→Tangent W m e}
    (hY:One (rotor hm hl ha' ht) Y) (x:W) :
    One (rotor hm hl ha' ht) (stages Y x) := by
  refine ⟨fun g=>(hY.near g).mono fun u hu=>congrArg (pre x) hu,fun g h=>?_⟩
  change pre x (Y (g*h))=pre x (Y g)+spin a' t m e g (pre x (Y h))
  rw [hY.add,map_add]
  exact congrArg (pre x (Y g)+·) (scaled_spin x _ _)

variable [Fintype I]

/-- Equality of cups uses the atom expansion.  There is no division
by the order of the clock group or by its conductor. -/
theorem carry_cup {P:R→+*W} (hP:∀j,P (a j)=a' j)
    (ha:Wave e a) (ha':Wave e a') (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    (x:R) (D:Board m s e) (Y:G→Tangent W m e) :
    (M.pair hm hl ha hs ht ho).cup (M.source a x D) (carry P ∘ Y) =
      (N.pair hm hl ha' hs ht ho).cup (N.source a' (P x) D) Y := by
  funext g f
  change M.chord hm hl e (M.source a x D g) (spin a t m e g (carry P (Y f)))=
    N.chord hm hl e (N.source a' (P x) D g) (spin a' t m e g (Y f))
  rw [←carry_spin hP]
  simp only [source,map_sum,apply_sum_hom,left_atom]
  apply Finset.sum_congr rfl
  intro i _
  change weil hm hl e (flux D g i) (spin a' t m e g (Y f) (P (x*a i))) = _
  rw [map_mul P,hP]

/-- A low class is legitimate if its pullback is the specified actual
high class up to a coboundary, with one common scalar. -/
def Descends (ha:Wave e a) (ht:Hand t) (P:R→+*W) (δ:R)
    (E:Board m t e) (Y:G→Tangent W m e) : Prop :=
  Exact (rotor hm hl ha ht) (M.source a δ E - carry P ∘ Y)

theorem Descends.scaled {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board m t e} {Y:G→Tangent W m e}
    {M:Dial J R} {hm:m≠0} {hl:m≠1}
    (h:Descends M hm hl ha ht P δ E Y) (x:R) :
    Descends M hm hl ha ht P (x*δ) E (stages Y (P x)) := by
  have he:pre x ∘ (M.source a δ E - carry P ∘ Y)=
      M.source a (x*δ) E - carry P ∘ stages Y (P x) := by
    funext g
    simp only [Function.comp_apply,Pi.sub_apply,map_sub]
    congr 1
    · simp only [source,map_sum,pre_atom,mul_assoc]
    · apply AddMonoidHom.ext
      intro u
      change Y g (P (x*u))=Y g (P x*P u)
      rw [map_mul]
  unfold Descends
  rw [←he]
  exact scaled_exact hm hl x ha ht h

theorem Descends.neutral {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board m t e} {Y:G→Tangent W m e}
    {M:Dial J R} {hm:m≠0} {hl:m≠1}
    (h:Descends M hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (hp:Function.Surjective P) (ha':Wave e a') (hs:Hand s) (ho:∀g,s g+t g=0)
    (D:Board m s e) (x y:W) :
    neutral e ((N.pair hm hl ha' hs ht ho).cup (N.source a' x D) (stages Y y)) := by
  obtain ⟨x,rfl⟩:=hp x
  obtain ⟨y,rfl⟩:=hp y
  rw [←carry_cup M N hm hl hP ha ha' hs ht ho x D]
  have h₀:=M.source_neutral hm hl ha hs ht ho x (y*δ) D E
  have h₁:=(M.pair hm hl ha hs ht ho).exact_right (M.source_one hm hl ha hs x D)
    (h.scaled y)
  rw [Pair.sub_right] at h₁
  simpa only [sub_sub_cancel] using h₀.sub h₁

theorem Descends.paid {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board m t e} {Y:G→Tangent W m e}
    {M:Dial J R} {hm:m≠0} {hl:m≠1}
    (h:Descends M hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (ha':Wave e a') {x:R} (hx:Exact (rotor hm hl ha' ht) (stages Y (P x))) :
    Exact (rotor hm hl ha ht) (M.source a (x*δ) E) := by
  obtain ⟨p,hp⟩:=h.scaled x
  obtain ⟨q,hq⟩:=carry_exact hm hl hP ha ha' ht hx
  refine ⟨p+q,fun g=>?_⟩
  have he:=hp g
  rw [Pi.sub_apply,hq] at he
  rw [sub_eq_iff_eq_add.mp he,point,point,point,map_add]
  abel

theorem Descends.chosen {P:R→+*W} {δ:R}
    {ha:Wave e a} {ht:Hand t} {E:Board m t e} {Y:G→Tangent W m e}
    {M:Dial J R} {hm:m≠0} {hl:m≠1}
    (h:Descends M hm hl ha ht P δ E Y) (hP:∀j,P (a j)=a' j)
    (ha':Wave e a') (V:Finset R)
    (hv:∀x∈V,∀y∈V,Exact (rotor hm hl ha ht) (M.source a ((x-y)*δ) E)→x=y) :
    ∃T:Finset W,T.card=V.card ∧
      ∀x∈T,∀y∈T,Exact (rotor hm hl ha' ht) (stages Y (x-y)) → x=y := by
  have ht₀ (x:R) (hx:x∈V) (y:R) (hy:y∈V)
      (he:Exact (rotor hm hl ha' ht) (stages Y (P x-P y))) : x=y :=
    hv x hx y hy (h.paid hP ha' (x:=x-y) (by rw [map_sub]; exact he))
  refine ⟨V.image P,Finset.card_image_iff.mpr ?_,?_⟩
  · intro x hx y hy he
    refine ht₀ x hx y hy ?_
    rw [he,sub_self,map_zero]
    exact ⟨0,fun g=>by rw [point,map_zero,sub_zero]; rfl⟩
  · intro x hx y hy he
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv',rfl⟩:=Finset.mem_image.mp hy
    exact congrArg P (ht₀ u hu v hv' he)


theorem scaled_rank (B:Module.Basis J O R) {δ:O} (hn:δ≠0) (z:R) :
    imageRank (algebraMap O R δ*z)=imageRank z := by
  letI:Module.Free O R:=Module.Free.of_basis B
  let A := LinearMap.range (Algebra.lmul O R z)
  let T := LinearMap.range (Algebra.lmul O R (algebraMap O R δ*z))
  let L:A→ₗ[O]T:= ((δ • LinearMap.id : R→ₗ[O]R).comp A.subtype).codRestrict T (by
    rintro ⟨v,w,hw⟩
    change z*w=v at hw
    refine ⟨w,?_⟩
    change algebraMap O R δ * z * w=δ • v
    rw [Algebra.smul_def,mul_assoc,hw])
  have hi:Function.Bijective L:=by
    constructor
    · intro x y h
      apply Subtype.ext
      apply smul_right_injective R hn
      exact congrArg Subtype.val h
    · rintro ⟨y,v,hv⟩
      refine ⟨⟨z*v,⟨v,rfl⟩⟩,Subtype.ext ?_⟩
      change algebraMap O R δ*z*v=y at hv
      change δ • (z*v)=y
      rwa [Algebra.smul_def,←mul_assoc]
  exact (LinearEquiv.ofBijective L hi).finrank_eq.symm

theorem discount {m₀:ℚ} (h₀:(m₀:k)≠0) (h₁:(m₀:k)≠1)
    {n h K c l c₀ l₀:ℕ} {ε:ℚ} {j:I} {ζ:PadicAlgCl 2} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
    {Z:Points (m₀:ℂ_[2])→+ℂ_[2]} (sample:Sample K ε m₀)
    (ha:Wave e a) (ha':Wave e a') (hs:Axis s j ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=j)
    (hj:j+j=0) (hmiddle:a' j= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m₀) Z)
    (D:Board (m₀:k) s e) (hD:UnitRow m₀ g ζ Z f x h s j a' e D)
    {z:R} {P:R→+*W} {δ:O} (hδ:δ≠0) (hP:∀i,P (a i)=a' i)
    (hp:Function.Surjective P)
    (hTag:Tag R (Fintype.card J) n c₀ l (algebraMap O R δ*z))
    (hLow:Tag W (Fintype.card J') n c l₀ 0)
    (E:Board (m₀:k) t e) (hy':M.Detected h₀ h₁ ha ht n E z)
    {Y:G→Tangent W (m₀:k) e} (hY:One (rotor h₀ h₁ ha' ht) Y)
    (hd:M.Descends h₀ h₁ ha ht P (algebraMap O R δ) E Y)
    {ι:Type} (X:ι→G→Tangent W (m₀:k) e)
    (hX:∀i,One (rotor h₀ h₁ ha' hs.toHand) (X i))
    (he:∀i v,neutral e ((N.pair h₀ h₁ ha' hs.toHand ht ho).cup (X i) (stages Y v))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J'-imageRank z)+6*Fintype.card J'+c*Fintype.card J'+l*imageRank z)),
    ∀i i',φ i=φ i'→∃v p,X i-X i'=N.source a' v D+point (rotor h₀ h₁ ha' hs.toHand) p:=by
  obtain ⟨U,_,hU,_,hu,_⟩:=hLow e
  obtain ⟨_,A,_,hA,_,hA'⟩:=hTag e
  obtain ⟨hz,_,b,hb,hval⟩:=hD
  obtain ⟨w,hw,hbound⟩:=hy'
  rw [scaled_rank M.b hδ] at hA
  have hv:∀r∈A,∀v∈A,Exact (rotor h₀ h₁ ha ht)
      (M.source a ((r-v)*algebraMap O R δ) E) → r = v := by
    intro r hr v hv he
    apply hA' (algebraMap O R δ*w)
      (by rw [←mul_sub]; exact dvd_mul_of_dvd_right hw _) r hr v hv
    convert hbound _ he using 1
    ring
  obtain ⟨B,hB,hB'⟩:=hd.chosen hP ha' A hv
  have hB₀:2^((e-l)*imageRank z)≤B.card:=hA.trans_eq hB.symm
  letI:=finite_tangent N.b h₀ h₁ e
  refine (N.pair h₀ h₁ ha' hs.toHand ht ho).taring
    (F:=N.voice a' D) (H:=stages Y) X
    (fun v=>N.source_one h₀ h₁ ha' hs.toHand v D)
    (One_stages h₀ h₁ ha' ht hY)
    (Descends.neutral N hd hP hp ha' hs.toHand ho D) hX he U B ?_ hB'
    (credit hU hB₀ (fixed_count h₀ h₁ ha' hs.toHand N.b
      (g:=y) (by rw [hy,hmiddle]))
      (fixed_count h₀ h₁ ha' ht N.b
        (g:=y) (by rw [resonance hs ht hj ho hy,hmiddle])) (order_tangent N.b h₀ h₁ e))
  intro v hv r hr h
  apply hu v hv r hr
  have hdiv:=N.source_signal h₀ h₁ ha' hs.toHand (v-r) D mark hζ hx hb sample hZ
    j hmiddle hz hs.fixed hs.anti h
  rw [hval] at hdiv
  convert hdiv using 1
  ring

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {a:I→R} {a':I→W}
    {a₀ b₀:Γ ℚ} {D:I→Geom m}
    {T:R→+*W} {M:Dial J R}

theorem weigh {Y:(Γ ℚ)→W→+Geom m} (hy:Weave.Thread (cutGroup χ) a' b e Y) (u:W) :
    Weave.Thread (cutGroup χ) a' b e (fun x=>(Y x).comp (AddMonoidHom.mulLeft u)) := by
  refine ⟨fun x hx t=>hy.apt _ hx _,fun t=>hy.near (u*t),fun x hx y hy'=>?_⟩
  apply AddMonoidHom.ext
  intro t
  change Y (x*y) (u*t)=Y x (u*t)+act m x (Y y (u*(a' (b x)*t)))
  rw [hy.law _ hx _ hy',AddMonoidHom.add_apply,Weave.step_at,mul_left_comm u]

/-- The scaled row is recovered by reading *the same* shift and
subtracting one global coboundary. -/
def ChargedLift (χ:Quad ℚ) (M:Dial J R) (a:I→R) (T:R→+*W) (b:(Γ ℚ)→I)
    (e C:ℕ) (D:I→Geom m) (a₀ b₀:(Γ ℚ)) (δ:R) (Y:(Γ ℚ)→W→+Geom m) : Prop :=
  ∃w:R→+Geom m,(∀t,(2:ℕ)^e • w t=0) ∧ ∀g∈cutGroup χ,∀v:R,
    Y g (T v)=
      (∑j,(PadicInt.toZModPow e (M.coeff (v*(δ*a j)))).val •
        ((2:ℕ)^C • shiftedPair m b (orient m a₀ b₀ D) g j)) -
      (act m g (w (a (-b g)*v))-w v)

lemma ChargedLift.prepaid {δ:R} {Y:(Γ ℚ)→W→+Geom m}
    (hy:ChargedLift χ M a T b e C D a₀ b₀ δ Y) (x:R) :
    ChargedLift χ M a T b e C D a₀ b₀ (x*δ)
      (fun g=>(Y g).comp (AddMonoidHom.mulLeft (T x))) := by
  obtain ⟨w,hw,h⟩:=hy
  refine ⟨w.comp (AddMonoidHom.mulLeft x),fun t=>hw _,fun g hg v=>?_⟩
  have hm (x y:R) : AddMonoidHom.mulLeft x y=x*y := rfl
  have hm' (x y:W) : AddMonoidHom.mulLeft x y=x*y := rfl
  simp only [AddMonoidHom.comp_apply,hm,hm',←map_mul T,h g hg]
  rw [mul_left_comm x (a (-b g))]
  simp only [show ∀j,(x*v)*(δ*a j)=v*(x*δ*a j) from fun j=>by ring]


end ReciprocalSums.DescentCohomology.Braid
end

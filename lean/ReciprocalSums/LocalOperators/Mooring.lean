import ReciprocalSums.LocalOperators.Braid
import ReciprocalSums.LocalOperators.Glasses
import ReciprocalSums.Descent.LocalBack
import ReciprocalSums.WeilPairing.Odd

/-! Inflate a *single* physical cochain and its opposite
Kummer table to a common finite permutation module over the cut group.
No limited-order approximation to the Galois action is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ} {I:Type} [AddCommGroup I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F F':cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (m:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}

def strand (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ)
    (a:I→AdjoinRoot p) (X:Tape (m:cutField χ) p) (c:AdjoinRoot p)
    (g:Γ ℚ) (j:I):Geom m :=
  abroad i m (X (A.pull g) (c*a j))

theorem vanish_difference {V:Type} [CommRing V] {Y:Type} [AddCommGroup Y]
    (f:V→+Y) (h:∀x,(2:ℕ)^e • f x=0) {x y:V} (hxy:(2:V)^e ∣ x-y):
    f x=f y:=by
  obtain ⟨z,hz⟩:=hxy
  rw [←sub_eq_zero,←map_sub,hz,show (2:V)^e=(((2:ℕ)^e:ℕ):V) by simp,
    ←nsmul_eq_mul,map_nsmul,h]

theorem strand_thread (he:Intertwines i ρ) (ha:Wave e a)
    (hx:Strict (m:cutField χ) s v B F p e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g)) (c:AdjoinRoot p):
    Thread (cutGroup χ) b e (strand A i m a X c):=by
  refine ⟨fun g _ j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · rw [strand,←map_nsmul,hx.capped,map_zero]
  · exact (A.cont.continuousAt.eventually (hx.continuousAt (c*a j) (A.pull g))).mono
      fun y hy=>congrArg (abroad i m) hy
  have hd:(2:AdjoinRoot p)^e ∣ c*a (j+b g)-phase p s v (A.pull g)*(c*a j):=by
    rw [←hw g hg,mul_comm (a (b g)),mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right (ha.shift _ _) _
  unfold strand
  rw [A.mul g hg f hf,hx.rule,map_add,←vanish_difference _ (hx.capped _) hd,
    abroad_act he,A.on_cut g hg,add_comm]

theorem strand_place (he:Intertwines i ρ) (ha:Aligned i F' a₀)
    (hx:Strict (m:cutField χ) s v B F p e X) (a:I→AdjoinRoot p) (c:AdjoinRoot p):
    restrictAt dyad a₀⁻¹ (strand A i m a X c)=
      fun g j=>(hx.atSite F' g (c*a j)).val:=by
  funext σ j
  change mapGeom (Rat.castHom k₂) m (act m (a₀⁻¹)⁻¹ (abroad i m
    (X (A.pull (twistedRes dyad a₀⁻¹ σ)) (c*a j))))=
      ReciprocalSums.DescentCohomology.Bank.place m F' (X (resGal F' σ) (c*a j))
  rw [ha.at_return A he σ,inv_inv]
  change branchAt m a₀ (abroad i m (X (resGal F' σ) (c*a j))) = _
  rw [ha.point,here_abroad]

theorem strand_zero (he:Intertwines i ρ) (ha:Aligned i F a₀)
    (hx:Strict (m:cutField χ) s v B F p e X) (a:I→AdjoinRoot p) (c:AdjoinRoot p)
    (g:G₂) (j:I):
    restrictAt dyad a₀⁻¹ (strand A i m a X c) g j=0:=by
  rw [strand_place A he ha hx,hx.atSite_strict]
  rfl

def shiftedPair (m:ℚ) (b:Γ ℚ→I) (Y:I→Geom m) (g:Γ ℚ) (j:I):Geom m:=
  act m g (Y (j+b g))-Y j

theorem pair_thread (hb:Motion (cutGroup χ) b) (Y:I→Geom m)
    (hy:∀g∈cutGroup χ,∀j,act m g ((2:ℕ)^e • Y (j+b g))=(2:ℕ)^e • Y j):
    Thread (cutGroup χ) b e (shiftedPair m b Y):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · change (2:ℕ)^e • (actHom m g (Y (j+b g))-Y j)=0
    rw [smul_sub,←map_nsmul,sub_eq_zero]
    exact hy g hg j
  · filter_upwards [hb.near g,ReciprocalSums.WeilPairing.Clock.loc_act (Y (j+b g)) g] with h hh hi
    rw [shiftedPair,hh,hi,shiftedPair]
  rw [shiftedPair,shiftedPair,shiftedPair,hb.plus g hg f hf,←add_assoc,act_mul]
  change _=actHom m g (_-_)+_
  rw [map_sub]
  change _=(act m g _ - act m g _)+_
  abel

def orient (m:ℚ) (a₀ b₀:Γ ℚ) (D:I→Geom m) (j:I):Geom m:=
  act m (a₀⁻¹*b₀) (D (-j))

theorem oriented_thread (hb:Motion (cutGroup χ) b) (hs:χ b₀=χ a₀)
    {P D:I→Geom m} (hd:∀j,(2:ℕ)^e • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g)):
    Thread (cutGroup χ) b e (shiftedPair m b (orient m a₀ b₀ D)):=by
  have hz:a₀⁻¹*b₀∈cutGroup χ:=by
    change χ (a₀⁻¹*b₀)=1
    rw [map_mul,map_inv,hs,inv_mul_cancel]
  refine pair_thread hb _ fun g hg j=>?_
  change act m g ((2:ℕ)^e • actHom m (a₀⁻¹*b₀) (D (-(j+b g))))=
    (2:ℕ)^e • actHom m (a₀⁻¹*b₀) (D (-j))
  rw [←map_nsmul,←map_nsmul,hd,hd]
  change act m g (act m (a₀⁻¹*b₀) _) = act m (a₀⁻¹*b₀) _
  rw [hp _ hz,hp _ hz,hp _ hg]
  congr 1
  abel

theorem pair_place {t:G₂→I} (a₀ b₀:Γ ℚ) (D:I→Geom m)
    (ho:∀g,b (twistedRes dyad a₀⁻¹ g)+t g=0):
    restrictAt dyad a₀⁻¹ (shiftedPair m b (orient m a₀ b₀ D))=
      shifted (m:k₂) t (fun j=>branchAt m b₀ (D (-j))):=by
  have hh (j:I):twistedPoint dyad a₀⁻¹ m (orient m a₀ b₀ D j)=
      branchAt m b₀ (D (-j)):=by
    change mapGeom (Rat.castHom k₂) m (act m (a₀⁻¹)⁻¹ (act m (a₀⁻¹*b₀) (D (-j))))=_
    rw [inv_inv,←act_mul,mul_inv_cancel_left]
    rfl
  funext g j
  rw [restrictAt,shiftedPair,map_sub,twisted_action,hh,hh,
      eq_neg_of_add_eq_zero_left (ho g),←sub_eq_add_neg]
  rfl

end ReciprocalSums.DescentCohomology.Braid
end

/-! Same source, opposite slot: the value at the
strict place is zero. The other place receives the actual dual
Kummer cup once the specific odd local conditions have been paid. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {m d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:Polynomial (Store n)} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (m:cutField χ) p} {a:I→AdjoinRoot p} {b:Γ ℚ→I}
    {P D:I→Geom m} {u t:G₂→I}
    {J:Type} [Fintype J] (M:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial J (AdjoinRoot p))

theorem connect
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a) (hx:Strict (m:cutField χ) s v B F₂ p e X)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase p s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (Y:Board (m:k₂) t e) (hY:∀j,Y.val j=branchAt m b₀ (D (-j)))
    (c:AdjoinRoot p)
    (hod:OddZero χ (2^e)
      (braid hm hl b e (strand A i m a X c) (shiftedPair m b (orient m a₀ b₀ D)))):
    neutral e ((M.pair (place_ne_zero dyad hm) (place_ne_one dyad hl) hv hu ht ho).cup
      (hx.atSite F₁) (M.source a c Y)):=by
  obtain ⟨z,hz⟩:=align i F₂
  have hn:χ a₀⁻¹≠χ z⁻¹:=by rw [map_inv,map_inv,Ne,inv_inj];exact ha.sign hz hF
  have hi (g:G₂):twistedRes dyad z⁻¹ g∈cutGroup χ:=by
    change z⁻¹*resGal (Rat.castHom k₂) g*(z⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact hz.inside he g
  have hr' (g:G₂):b (twistedRes dyad a₀⁻¹ g)+t g=0:=by
    change (b ∘ twistedRes dyad a₀⁻¹) g+_=0
    rw [hr,ho]
  have h:=to_other hm hl hd hχ hi hn hb (strand_thread A he hv hx hw c)
    (oriented_thread hb hbb hD hp) hod (strand_zero A he hz hx a c)
  rw [hr,strand_place A he ha hx,pair_place a₀ b₀ D hr',←funext hY] at h
  exact local_receipt M _ _ hv hu ht ho _ c Y h

end ReciprocalSums.DescentCohomology.Braid
end

/-! Coboundaries in the two permutation modules,
with the entire finite orbit, not just a character. The same exponent
is used before and after removing them. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Finset Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ} {X Y:Γ K→I→Geom m} {x y z:I→Geom m}

def dot (b:Γ K→I) (g:Γ K) (x:I→Geom m) (j:I):Geom m:=act m g (x (j+b g))

def light (e:ℕ) (x:I→Geom m):Prop:=∀j,(2:ℕ)^e • x j=0

lemma light.add (hx:light e x) (hy:light e y):light e (x+y):=by
  intro j
  rw [Pi.add_apply,smul_add,hx j,hy j,zero_add]

lemma light.sub (hx:light e x) (hy:light e y):light e (x-y):=by
  intro j
  rw [Pi.sub_apply,smul_sub,hx j,hy j,sub_self]

lemma light.dot (hx:light e x) (b:Γ K→I) (g:Γ K):light e (Braid.dot b g x):=
  fun _=>actuated g (hx _)

lemma dot_mul (hb:Motion H b) {g f:Γ K} (hg:g∈H) (hf:f∈H) (x:I→Geom m):
    dot b (g*f) x=dot b g (dot b f x):=by
  funext j
  simp only [dot,hb.plus g hg f hf,act_mul,add_assoc]

lemma dot_sub (b:Γ K→I) (g:Γ K) (x y:I→Geom m):
    dot b g (x-y)=dot b g x-dot b g y:=by
  funext j
  exact map_sub (actHom m g) _ _

lemma Thread.bright (hx:Thread H b e X) {g:Γ K} (hg:g∈H):light e (X g):=hx.apt g hg

lemma Thread.step (hx:Thread H b e X) {g f:Γ K} (hg:g∈H) (hf:f∈H):
    X (g*f)=dot b g (X f)+X g:=funext (hx.law _ hg _ hf)

def slip (b:Γ K→I) (x:I→Geom m) (g:Γ K):=dot b g x-x

lemma slipped (hb:Motion H b) (hx:light e x):Thread H b e (slip b x):=by
  refine ⟨fun g _=> (hx.dot b g).sub hx,fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hb.near g,ReciprocalSums.WeilPairing.Clock.loc_act (x (j+b g)) g] with v hv h
    change act m v (x (j+b v))-x j=act m g (x (j+b g))-x j
    rw [hv,h]
  have he:slip b x (g*f)=dot b g (slip b x f)+slip b x g:=by
    unfold slip
    rw [dot_mul hb hg hf,dot_sub]
    abel
  exact congrFun he

lemma Thread.minus (hx:Thread H b e X) (hy:Thread H b e Y):Thread H b e (X-Y):=by
  refine ⟨fun g hg=>(hx.bright hg).sub (hy.bright hg),fun j g=>?_,fun g hg f hf=>?_⟩
  · filter_upwards [hx.near j g,hy.near j g] with v hv hw
    exact congrArg₂ (·-·) hv hw
  have h:(X-Y) (g*f)=dot b g ((X-Y) f)+(X-Y) g:=by
    simp only [Pi.sub_apply,hx.step hg hf,hy.step hg hf,dot_sub]
    abel
  exact congrFun h

variable [Fintype I]
lemma dot_near (hb:Motion H b) (x:I→Geom m):Loc (fun g=>dot b g x):=by
  intro g
  filter_upwards [hb.near g,eventually_all.mpr (fun j:I=>
    ReciprocalSums.WeilPairing.Clock.loc_act (x (j+b g)) g)] with v hv h
  funext j
  rw [dot,dot,hv,h]

lemma Thread.local_row (hx:Thread H b e X): Loc X:=fun g=>
  (eventually_all.mpr (fun j=>hx.near j g)).mono fun _ h=>funext h

variable (hm:m≠0) (hl:m≠1)
def silk (e:ℕ) (x y:I→Geom m):=∏j,pairing hm hl e (x j) (y j)

lemma silk_left (hx:light e x) (hy:light e y) (hz:light e z):
    silk hm hl e (x+y) z=silk hm hl e x z*silk hm hl e y z:=by
  unfold silk
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_left hm hl (hx j) (hy j) (hz j)

lemma silk_right (hx:light e x) (hy:light e y) (hz:light e z):
    silk hm hl e x (y+z)=silk hm hl e x y*silk hm hl e x z:=by
  unfold silk
  rw [←prod_mul_distrib]
  exact prod_congr rfl fun j _=>bi_right hm hl (hx j) (hy j) (hz j)

lemma silk_root (hx:light e x) (hy:light e y):
    (silk hm hl e x y)^(2^e:ℕ)=1:=by
  rw [silk,←prod_pow]
  exact prod_eq_one fun j _=>ReciprocalSums.WeilPairing.root hm hl (hx j) (hy j)

lemma silk_map (b:Γ K→I) (g:Γ K) (e:ℕ) (x y:I→Geom m):
    actU g (silk hm hl e x y)=silk hm hl e (dot b g x) (dot b g y):=by
  unfold silk
  rw [←Equiv.prod_comp (Equiv.addRight (b g))
    (fun j=>pairing hm hl e (x j) (y j)),map_prod]
  exact prod_congr rfl fun j _=>equivariant hm hl g e _ _

lemma weave_left (hy:Thread H b e Y) (hx:light e x):
    Split H (2^e) (braid hm hl b e (slip b x) Y):=by
  refine ⟨fun g=>silk hm hl e x (Y g),fun g=>?_,fun g hg=>
    ⟨silk_root hm hl hx (hy.bright hg),fun f hf=>?_⟩⟩
  · exact (hy.local_row g).mono fun _ h=>congrArg (silk hm hl e x) h
  change silk hm hl e (dot b g x-x) (dot b g (Y f))=
    silk hm hl e x (Y g)*actU g (silk hm hl e x (Y f))/silk hm hl e x (Y (g*f))
  have hd:=(hy.bright hf).dot b g
  rw [silk_map hm hl b,hy.step hg hf,silk_right hm hl hx hd (hy.bright hg)]
  have he:=silk_left hm hl ((hx.dot b g).sub hx) hx hd
  rw [sub_add_cancel] at he
  rw [he,mul_left_comm,mul_comm (silk hm hl e x (Y g)),mul_div_cancel_right]

lemma weave_right (hx:Thread H b e X) (hb:Motion H b) (hy:light e y):
    Split H (2^e) (braid hm hl b e X (slip b y)):=by
  refine ⟨fun g=>(silk hm hl e (X g) (dot b g y))⁻¹,fun g=>?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · filter_upwards [hx.local_row g,dot_near hb y g] with v hv hw
    rw [hv,hw]
  · rw [inv_pow,silk_root hm hl (hx.bright hg) (hy.dot b g),inv_one]
  change silk hm hl e (X g) (dot b g (dot b f y-y))=
    (silk hm hl e (X g) (dot b g y))⁻¹*actU g (silk hm hl e (X f) (dot b f y))⁻¹/
      (silk hm hl e (X (g*f)) (dot b (g*f) y))⁻¹
  have hd:=(hy.dot b f).dot b g
  rw [dot_sub,map_inv,silk_map hm hl b,hx.step hg hf,dot_mul hb hg hf,
    silk_left hm hl ((hx.bright hf).dot b g) (hx.bright hg) hd]
  have he:=silk_right hm hl (hx.bright hg) (hd.sub (hy.dot b g)) (hy.dot b g)
  rw [sub_add_cancel] at he
  rw [he,div_inv_eq_mul,mul_assoc,inv_mul_cancel_left,←mul_assoc,
    mul_comm (_⁻¹),mul_assoc,inv_mul_cancel,mul_one]

end ReciprocalSums.DescentCohomology.Braid
end

/-! If the adjusted rows are unramified, the pairing
splits on the full decomposition group. One row being a boundary
there suffices, even if the other row is ramified. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent Finset Filter
open scoped Classical Topology
variable {K:Type} [Field K] [CharZero K] {m:K} {I:Type} [AddCommGroup I]
    {H:Subgroup (Γ K)} {b:Γ K→I} {e:ℕ} {X Y Z:Γ K→I→Geom m}
    {x y:I→Geom m}

theorem combine {c s t:Γ K→Γ K→(Ω K)ˣ}
    (hs:Split H (2^e) s) (ht:Split H (2^e) t)
    (he:∀g∈H,∀f∈H,c g f=s g f*t g f):Split H (2^e) c:=by
  obtain ⟨p,hp,hp'⟩:=hs
  obtain ⟨q,hq,hq'⟩:=ht
  refine ⟨fun g=>p g*q g,fun g=>?_,fun g hg=>⟨?_,fun f hf=>?_⟩⟩
  · filter_upwards [hp g,hq g] with v h₁ h₂
    rw [h₁,h₂]
  · rw [mul_pow,(hp' _ hg).1,(hq' _ hg).1,mul_one]
  rw [he g hg f hf,(hp' _ hg).2 f hf,(hq' _ hg).2 f hf]
  simp only [Descent.boundary,map_mul,div_eq_mul_inv,mul_inv_rev]
  ac_rfl

variable [Fintype I] (hm:m≠0) (hl:m≠1)

theorem left_total (hy:Thread H b e Y) (hx:light e x)
    (he:∀g∈H,X g=slip b x g):Split H (2^e) (braid hm hl b e X Y):=by
  obtain ⟨p,hp,hp'⟩:=weave_left hm hl hy hx
  refine ⟨p,hp,fun g hg=>⟨(hp' _ hg).1,fun f hf=>?_⟩⟩
  change silk hm hl e (X g) (dot b g (Y f))=_
  rw [he g hg]
  exact (hp' _ hg).2 f hf

theorem left_pay (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:light e x) (hs:Split H (2^e) (braid hm hl b e (X-slip b x) Y)):
    Split H (2^e) (braid hm hl b e X Y):=by
  apply combine hs (weave_left hm hl hy h)
  intro g hg f hf
  have he:=silk_left hm hl ((hx.minus (slipped hb h)).bright hg)
    ((slipped hb h).bright hg) ((hy.bright hf).dot b g)
  rw [Pi.sub_apply,sub_add_cancel] at he
  exact he

theorem right_pay (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (h:light e y) (hs:Split H (2^e) (braid hm hl b e X (Y-slip b y))):
    Split H (2^e) (braid hm hl b e X Y):=by
  apply combine hs (weave_right hm hl hx hb h)
  intro g hg f hf
  have he:=silk_right hm hl (hx.bright hg)
    (((hy.minus (slipped hb h)).bright hf).dot b g) (((slipped hb h).bright hf).dot b g)
  rw [Pi.sub_apply,dot_sub,sub_add_cancel,←dot_sub] at he
  exact he

theorem flat_at (b:Γ K→I) (e:ℕ) (X Y:Γ K→I→Geom m) {g:Γ K}
    (hx:X g=0) (hy:Y g=0) (f:Γ K):
    braid hm hl b e X Y g f=1 ∧ braid hm hl b e X Y f g=1:=by
  constructor
  · apply prod_eq_one
    intro j _
    rw [line,hx,Pi.zero_apply,pairing_flip,pairing,Symbols.at_null]
    exact inv_one
  apply prod_eq_one
  intro j _
  rw [line,hy,Pi.zero_apply,act_zero,pairing,Symbols.at_null]
  rfl

def paid (H:Subgroup (Γ K)) (b:Γ K→I) (e:ℕ)
    (X:Γ K→I→Geom m) (R:Set (Γ K)):Prop:=
  ∃x:I→Geom m,light e x ∧ ∀g∈H,g∈R→X g=slip b x g

theorem clean (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    {R:Set (Γ K)} (hX:paid H b e X R) (hY:paid H b e Y R)
    (hfree:∀c:Γ K→Γ K→(Ω K)ˣ,Cycle H (2^e) c→
      (∀g∈H,g∈R→∀f∈H,c g f=1 ∧ c f g=1)→Split H (2^e) c) :
    Split H (2^e) (braid hm hl b e X Y):=by
  obtain ⟨x,hlx,h₁⟩:=hX
  obtain ⟨y,hly,h₂⟩:=hY
  apply left_pay hm hl hb hx hy hlx
  have hx':=hx.minus (slipped hb hlx)
  apply right_pay hm hl hb hx' hy hly
  refine hfree _ (cycle hm hl hb hx' (hy.minus (slipped hb hly))) ?_
  intro g hg h f _
  exact flat_at hm hl b e _ _ (g:=g)
    (by rw [Pi.sub_apply,h₁ g hg h,sub_self]) (by rw [Pi.sub_apply,h₂ g hg h,sub_self]) f

end ReciprocalSums.DescentCohomology.Braid
end

/-! A single odd-place interface, for any degree and
including the ramified primes. The residue point is the same for
both coboundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.DescentCohomology.Tame ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.WeilPairing.Unramified Filter MulAction ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open scoped Classical Topology Pointwise
variable {H:Subgroup (Γ ℚ)} {m:ℚ} {I:Type} [AddCommGroup I] {e:ℕ}
    {b:Γ ℚ→I} {X Y:Γ ℚ→I→Geom m}

theorem Motion.at_place (hb:Motion H b) (v:Site) (a:GI):
    Motion (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a):=by
  refine ⟨hb.near.pre (twistedRes v a).continuous,fun g hg f hf=>?_,hb.stop⟩
  simp only [Function.comp_apply,map_mul]
  exact hb.plus (twistedRes v a g) hg (twistedRes v a f) hf

theorem Thread.at_place (hx:Thread H b e X) (v:Site) (a:GI):
    Thread (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a) e
      (restrictAt v a X):=by
  refine ⟨fun g hg j=>?_,fun j g=>?_,fun g hg f hf j=>?_⟩
  · rw [restrictAt,←map_nsmul,hx.apt (twistedRes v a g) hg,map_zero]
  · exact (((hx.near j).pre (twistedRes v a).continuous) g).mono
      fun f h=>congrArg (twistedPoint v a m) h
  rw [restrictAt,map_mul,hx.law (twistedRes v a g) hg (twistedRes v a f) hf,
    map_add,twisted_action]
  rfl

variable {p:ℕ} [Fact p.Prime]
abbrev subPlace (H:Subgroup (Γ ℚ)) (p:ℕ) [Fact p.Prime] (a:GI):=
  H.comap (atVertex p a).toMonoidHom

def cleared (H:Subgroup (Γ ℚ)) (b:Γ ℚ→I) (e:ℕ) (X Y:Γ ℚ→I→Geom m)
    (p:ℕ) [Fact p.Prime] (a:GI):Prop:=
  let U:=subPlace H p a
  let t:=b ∘ atVertex p a
  let C:=restrictAt (vertex p) a X
  let D:=restrictAt (vertex p) a Y
  (paid U t e C Set.univ) ∨
    ∃Q:Ideal ZI,Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
      (∀g:Γ ℚ_[p],atVertex p a g∈stabilizer GI Q) ∧
      paid U t e C {g|InQ Q (atVertex p a g)} ∧ paid U t e D {g|InQ Q (atVertex p a g)}

variable [Fintype I] (hm:m≠0) (hl:m≠1)

theorem cleared.total (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (oh:IsOpen (H:Set GI)) (ho:p≠2) (a:GI) (hc:cleared H b e X Y p a):
    Split (subPlace H p a) (2^e) (localValue (vertex p) a (braid hm hl b e X Y)):=by
  let U:=subPlace H p a
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=oh.preimage (atVertex p a).continuous
  have hcl:IsClosed (U:Set (Γ ℚ_[p])):=U.isClosed_of_isOpen ou
  letI:CompactSpace U:=isCompact_iff_compactSpace.mp hcl.isCompact
  rw [braid_at hm hl (vertex p) a (place_ne_zero _ hm) (place_ne_one _ hl)]
  rcases hc with ⟨x,hL,h⟩|⟨Q,hq,hp,hs,h₁,h₂⟩
  · exact left_total _ _ (hy.at_place (vertex p) a) hL (fun g hg=>h g hg trivial)
  apply clean _ _ (hb.at_place (vertex p) a) (hx.at_place (vertex p) a)
    (hy.at_place (vertex p) a) h₁ h₂
  intro c hcycle hz
  let ε:U→*GI:=(atVertex p a).toMonoidHom.comp U.subtype
  have hε:Continuous ε:=(atVertex p a).continuous.comp continuous_subtype_val
  let J:Set U:={x|InQ Q (ε x)}
  have hr:Rings J:=prime_rings (p:=p) ε hε Q (fun g=>hs g.val)
  obtain ⟨d,hd,hsum,hne,hd0⟩:=open_angle ho U ou a
  have hi (x:U) (hx:x∈J) : AtInertia p (atVertex p a x.val):=⟨Q,hq,hp,hx⟩
  exact free_split ou hr hd hsum hne (fun g hg=>hd0 g (hi g hg)) hcycle
    (fun g hg f=>hz g.val g.property hg f.val f.property)

theorem paid_everywhere {χ:Quad ℚ}
    (hb:Motion (cutGroup χ) b) (hx:Thread (cutGroup χ) b e X)
    (hy:Thread (cutGroup χ) b e Y)
    (h:∀r:ℕ,∀[Fact r.Prime],r≠2→∀a:GI,cleared (cutGroup χ) b e X Y r a):
    Compass.OddZero χ (2^e) (braid hm hl b e X Y):=by
  intro r hr ho a
  exact cleared.total hm hl hb hx hy (Center.cut_open χ) ho a (h r ho a)

end ReciprocalSums.DescentCohomology.Braid
end

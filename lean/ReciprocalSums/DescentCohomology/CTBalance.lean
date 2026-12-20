import ReciprocalSums.DescentCohomology.CTCarrier
import ReciprocalSums.DescentCohomology.CTQuay
import ReciprocalSums.DescentCohomology.CTLattice
import ReciprocalSums.DescentCohomology.CTBay

/-!
# A bounded-loss independent family of true shifted rows
Use the first *different* address of two integral coefficient vectors.
The bound does not accumulate one loss per coefficient.  In particular
it is independent of e and h at fixed width.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer LocalTwo FiniteRow
open scoped Classical
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] {p n b e j r d N:ℕ} {m ε:ℚ}
variable {l:Points (m:k)→+k} {t:Γ k→ℕ}

def blades (a:K) (u:Fin n→Index r) : Row a→+Row a where
  toFun x:=∑i:Fin n,(u i).val • move a i.val x
  map_zero':=by simp
  map_add' x y:=by simp only [map_add,smul_add,Finset.sum_add_distrib]

theorem blades_at (a:K) (u:Fin n→Index r) (x:Row a) (σ:Γ K) (j:ℕ) :
    blades a u x σ j=∑i:Fin n,(u i).val • x σ (j+i.val):=by
  change (∑i:Fin n,(u i).val • move a i.val x) σ j=_
  simp only [Finset.sum_apply,Pi.smul_apply]
  rfl

theorem blades_local (F:K→+*k) (u:Fin n→Index r) (x:Row (m:K)) :
    locate m F (blades (m:K) u x)=blades (m:k) u (locate m F x):=by
  funext σ j
  change place m F (blades (m:K) u x (resGal F σ) j)=_
  rw [blades_at,map_sum,blades_at]
  exact Finset.sum_congr rfl (fun _ _=>map_nsmul _ _ _)

theorem blades_wall {x:Row (m:k)} (hx:x∈Walls (m:k) t N e)
    (u:Fin n→Index r) : blades (m:k) u x∈Walls (m:k) t N e:=by
  change (∑i:Fin n,(u i).val • move (m:k) i.val x)∈_
  apply AddSubgroup.sum_mem
  intro i _
  exact AddSubgroup.nsmul_mem _ (Walls_step hx _) _

theorem log_scale (s:Sample p ε m) (hl:IsQLog l)
    {Q W:Points (m:k)} (hj:(1/2:ℝ)^j≤‖l Q‖)
    {u v:Index r} (h:(2:ℕ)^d • (u.val • Q-v.val • Q)=(2:ℕ)^e • W)
    (hr:r+d+j+1≤e) : u=v:=by
  obtain ⟨hm,hu,h4⟩:=data s
  have hw:=(hl.norm hm hu h4 W).2.1
  have hz:=congrArg (fun P:Points (m:k)=>‖l P‖) h
  simp only [map_nsmul,map_sub,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←sub_mul,
    norm_mul,norm_pow,FiveTermTwo.norm_two] at hz
  have hh:‖(u.val:k)-(v.val:k)‖≤(1/2:ℝ)^r:=by
    apply le_of_mul_le_mul_right _ (show 0<(1/2:ℝ)^(d+j) by positivity)
    calc
      _=(1/2:ℝ)^d * (‖(u.val:k)-(v.val:k)‖ * (1/2:ℝ)^j) := by rw [pow_add];ring
      _≤(1/2:ℝ)^d * (‖(u.val:k)-(v.val:k)‖ * ‖l Q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (norm_nonneg _)) (by positivity)
      _=(1/2:ℝ)^e * ‖l W‖:=hz
      _≤(1/2:ℝ)^(r+d+j+1)*2:=mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr) hw (norm_nonneg _) (by positivity)
      _=(1/2:ℝ)^r * (1/2:ℝ)^(d+j):=by rw [pow_succ,pow_add,pow_add,pow_add];ring
  have he:PadicInt.toZModPow (p:=2) r ((u.val:O)-(v.val:O))=0:=by
    rw [FiniteRow.small_iff,PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_natCast]
    exact hh
  rwa [map_sub,map_natCast,map_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    sub_eq_zero] at he

private theorem cmp_wall {A:Type} [AddCommGroup A] {a b c d:A} (h:b-d=a-c) : a-b=c-d:=by
  calc
    _ = (a-c-(b-d))+(c-d):=by abel
    _ = _ := by rw [h,sub_self,zero_add]

theorem top_scale (s:Sample p ε m) (hl:IsQLog l) {Q:Geom (m:k)} {P:Points (m:k)}
    (hP:(2:ℕ)^e • Q=base (m:k) P) (hj:(1/2:ℝ)^j≤‖l P‖)
    {x:Row (m:k)} {u v:Index r} (hx:x∈Walls (m:k) t (n+1) e)
    (hz:∀σ, x σ n=(2:ℕ)^d • (u.val • (act (m:k) σ Q-Q)-v.val • (act (m:k) σ Q-Q)))
    (hr:r+d+j+1≤e) : u=v:=by
  obtain ⟨z,hz₁,hz₂,rfl⟩:=hx
  let A:Geom (m:k):=(2:ℕ)^d • (u.val • Q-v.val • Q)-z n
  have hA (σ:Γ k):act (m:k) σ A=A:=by
    have hh:=hz σ
    rw [edge_head t hz₁,smul_sub u.val,smul_sub v.val,sub_sub_sub_comm,
      smul_sub] at hh
    change actHom (m:k) σ A=A
    unfold A
    rw [map_sub,map_nsmul,map_sub,map_nsmul,map_nsmul]
    exact cmp_wall hh
  obtain ⟨W,hW⟩:=(act_fixed _).mp hA
  apply log_scale s hl hj (W:=W) (d:=d) (e:=e) _ hr
  let f:Points (m:k)→+Geom (m:k):=pointHom (ι k) rfl
  have hf:Function.Injective f:=onPoints_injective (ι k) rfl
  apply hf
  change f W=A at hW
  change (2:ℕ)^e • Q=f P at hP
  simp only [map_nsmul,map_sub,hW,←hP]
  unfold A
  rw [smul_sub ((2:ℕ)^e),hz₂,sub_zero,smul_comm ((2:ℕ)^e) ((2:ℕ)^d),smul_sub ((2:ℕ)^e),
    smul_comm ((2:ℕ)^e) u.val,smul_comm ((2:ℕ)^e) v.val]

theorem lesser_blades {y:Row (m:k)} (hy:move (m:k) (n+1) y=0)
    {u v:Fin (n+1)→Index r} {i:Fin (n+1)} (h:∀a:Fin (n+1),a < i → u a = v a)
    (σ:Γ k) (q:ℕ) (hq:n-i.val≤q) :
    (blades (m:k) u y-blades (m:k) v y) σ q=
      (u i).val • y σ (q+i.val)-(v i).val • y σ (q+i.val):=by
  rw [Pi.sub_apply,Pi.sub_apply,blades_at,blades_at,←Finset.sum_sub_distrib]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun a _ ha=>?_)
  rcases lt_or_gt_of_ne ha with h'|h'
  · rw [h a h',sub_self]
  have hz:y σ (q+a.val)=0:=by
    have h₀:n+1≤q+a.val:=by omega
    have hf:=congrFun (congrFun hy σ) (q+a.val-(n+1))
    change y σ (q+a.val-(n+1)+(n+1))=0 at hf
    rwa [Nat.sub_add_cancel h₀] at hf
  rw [hz,smul_zero,smul_zero,sub_zero]

theorem first_diff (s:Sample p ε m) (hl:IsQLog l)
    {Q:Geom (m:k)} {P:Points (m:k)} (hP:(2:ℕ)^e • Q=base (m:k) P)
    (hj:(1/2:ℝ)^j≤‖l P‖)
    {y:Row (m:k)} (hy:move (m:k) (n+1) y=0)
    (hy':∀σ,y σ n=act (m:k) σ Q-Q)
    {u v:Fin (n+1)→Index r} (hN:n+1≤N)
    (h:(2:ℕ)^d • (blades (m:k) u y-blades (m:k) v y)∈Walls (m:k) t N e)
    (hr:r+(2*N+d)+j+1≤e) : u=v:=by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let w:=blades (m:k) u y-blades (m:k) v y
    let a:=n-i.val
    let b:=N-(a+1)
    have hb:a+1+b=N:=by dsimp [a,b];omega
    have hc:(2:ℕ)^d • w∈Walls (m:k) t (a+1+b) e:=by rw [hb];exact h
    have hz:∀σ:Γ k,∀q,a+1≤q→((2:ℕ)^d • w) (resGal (RingHom.id k) σ) q=0:=by
      intro σ q hq
      let τ:=resGal (RingHom.id k) σ
      change (2:ℕ)^d • ((blades (m:k) u y-blades (m:k) v y) τ q)=0
      change n-i.val+1≤q at hq
      have he:y τ (q+i.val)=0:=by
        have hh:n+1≤q+i.val:=by omega
        have hf:=congrFun (congrFun hy τ) (q+i.val-(n+1))
        change y τ (q+i.val-(n+1)+(n+1))=0 at hf
        rwa [Nat.sub_add_cancel hh] at hf
      rw [lesser_blades hy ih τ q (by omega),he,smul_zero,smul_zero,sub_zero,smul_zero]
    have hwall:=shrink_wall s (RingHom.id k) hc hz
    refine top_scale s hl hP hj hwall (d:=2*b+d) ?_ (by omega)
    intro σ
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_smul]
    change (4:ℕ)^b • ((2:ℕ)^d • ((blades (m:k) u y-blades (m:k) v y) σ a))=_
    rw [lesser_blades hy ih σ a le_rfl,show a+i.val=n by dsimp [a];omega,hy']

theorem blades_separate (s:Sample p ε m) (hl:IsQLog l)
    {y:Row (m:k)} (hv:Valued m l t n b e j y)
    {u v:Fin (n+1)→Index r}
    (h:(2:ℕ)^d • (blades (m:k) u y-blades (m:k) v y)∈Walls (m:k) t (n+1+b) e)
    (hr:r+(2*(n+1+b)+d)+j+1≤e) : u=v:=by
  obtain ⟨Y,hY,hy,Q,P,hP,hj,hy'⟩:=hv
  refine first_diff (t:=t) s hl hP hj hy hy' (show n+1≤n+1+b by omega) ?_ hr
  have h₁:=(Walls _ _ _ _).sub_mem (blades_wall hY u) (blades_wall hY v)
  rw [map_sub,map_sub,sub_sub_sub_comm,smul_sub]
  exact (Walls _ _ _ _).sub_mem h ((Walls _ _ _ _).nsmul_mem h₁ _)

end ReciprocalSums.DescentCohomology.Bank

/-!
# Comparing exact strict and ordinary rows on one sample
The labels are counted only after clearing a single primitive at the
strict place.  The first differing coefficient forces equality of the
entire ordinary label.  The strict claim is the arithmetic separation
at the same level (not merely a comparison of abstract cardinalities).
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves FiniteRow
open scoped Classical
variable {J A U W:Type} [Fintype J] [AddCommGroup A]
    {b e n c d r N:ℕ}

theorem balanced (S:A→Prop) (H:AddSubgroup A) (X:U→A) (Y:W→A)
    (hs:∀x y,S x→S y→S (x-y))
    (hx:∃f:U→Fin (2^(e*b)),∀i j,f i=f j→S ((2:ℕ)^d • (X i-X j)))
    (hy:∀i,S (Y i))
    (hw:∀Z:U×W→A,(∀i,S (Z i))→∃f:U×W→Fin (2^(e*N)),
      ∀i j,f i=f j→(2:ℕ)^c • (Z i-Z j)∈H)
    (hsep:∀i j k l,(2:ℕ)^c • ((2:ℕ)^d • (X i-X j)-(Y k-Y l))∈H→
      i=j ∧ k=l) :
    ∃f:U×W→Fin (2^(e*(N+b))),Function.Injective f:=by
  obtain ⟨f,hf⟩:=hx
  obtain ⟨p,hp,hfix⟩:=collapse f
  let Z:U×W→A:=fun i=>(2:ℕ)^d • (X i.1-X (p i.1))-Y i.2
  obtain ⟨q,hq⟩:=hw Z (fun i=>hs _ _ (hf _ _ (hp i.1)) (hy _))
  have hcost:e*b+e*N=e*(N+b):=by rw [Nat.mul_add,Nat.add_comm]
  let u:U×W→Fin (2^(e*b)):=fun i=>f i.1
  refine ⟨combine u q hcost,?_⟩
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  obtain ⟨h₁,h₂⟩:=split_eq u q hcost h
  have hj:=hfix i j h₁
  have hh:=hq _ _ h₂
  change (2:ℕ)^c • ((((2:ℕ)^d • (X i-X (p i)))-Y k)-((2:ℕ)^d • (X j-X (p j))-Y l))∈H at hh
  rw [hj,sub_sub_sub_comm,←smul_sub,sub_sub_sub_cancel_right] at hh
  exact Prod.ext (hsep _ _ _ _ hh).1 (hsep _ _ _ _ hh).2

theorem charge_size
    (h:∃f:(J→Index r)×(Fin (n+2)→Index r)→Fin (2^(e*(N+b))),Function.Injective f) :
    r*(Fintype.card J+(n+2))≤e*(N+b):=by
  obtain ⟨f,hf⟩:=h
  have he:=Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Index,ZMod.card] at he
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  rw [pow_mul,pow_add]
  exact he

theorem over_budget (hm:2*b≤Fintype.card J) (hN:N=n+1+b)
    (he:e=r+d) (hr:d*(N+b)<r)
    (h:∃f:(J→Index r)×(Fin (n+2)→Index r)→Fin (2^(e*(N+b))),Function.Injective f) :
    False:=by
  have h₁:=charge_size h
  have h₂:=Nat.mul_le_mul_left r (show N+b+1≤Fintype.card J+(n+2) by omega)
  rw [Nat.mul_succ] at h₂
  rw [he,Nat.add_mul] at h₁
  omega

end ReciprocalSums.DescentCohomology.Bank

namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.Dual Artin LocalTwo
open scoped Classical
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {K:Type} [Field K] [CharZero K] {J B:Type} [Fintype J] [Fintype B]
    {p a b c n N e r j d d₀ w f:ℕ} {m ε:ℚ}
    {s t:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
    {l:B→Dual.Char (Cell (m:K) (-1) s t I F a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)} {L:Points (m:k)→+k}

def liftKey (u:J→Index r) : J→O := fun i=>(u i).val

def leg (hm:(m:K)≠0) (hl:(m:K)≠1) (e:ℕ)
    (l:B→Dual.Char (Cell (m:K) (-1) s t I F a d₀ w))
    (D:(J→O)→ₗ[O](B→O)) (u:J→Index r) : Row (m:K) :=
  portion hm hl e (pick (K:=K) l (D (liftKey u)))

theorem leg_zero (hm:(m:K)≠0) (hl:(m:K)≠1) (e:ℕ)
    (l:B→Dual.Char (Cell (m:K) (-1) s t I F a d₀ w))
    (D:(J→O)→ₗ[O](B→O)) (u:J→Index r) :
    locate m F (leg hm hl e l D u)=0:=by
  funext σ q
  change place m F (portion hm hl e (pick (K:=K) l (D (liftKey u))) (resGal F σ) q)=0
  rw [portion_strict,Pi.zero_apply,map_zero]

theorem separate (sm:Sample p ε m) (hm:(m:K)≠0) (hl:(m:K)≠1)
    (hp:Complete (K:=K) l) (he:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    {y:Row (m:K)} (hL:IsQLog L)
    (hy:Valued m L (t ∘ resGal F) (n+1) b e j (locate m F y))
    (hN:N=n+1+b)
    (h₀:r+f+(2*N+(c+d)+1)≤e) (h₁:r+(2*(N+1)+c)+j+1≤e)
    (u v:J→Index r) (α β:Fin (n+2)→Index r)
    (h:(2:ℕ)^c • ((2:ℕ)^d • (leg hm hl e l D u-leg hm hl e l D v)-
      (blades (m:K) α y-blades (m:K) β y))∈Walls (m:K) t N e) :
    u=v ∧ α=β:=by
  have h₂:=locate_wall F h
  rw [map_nsmul,map_sub,map_nsmul,map_sub,leg_zero,leg_zero,sub_zero,
    smul_zero,zero_sub,smul_neg,map_sub,blades_local,blades_local] at h₂
  have h₃:=(Walls_mono (m:k) (t ∘ resGal F) (show N≤n+1+1+b by omega) e)
    (neg_mem_iff.mp h₂)
  have h₄:=blades_separate sm hL hy h₃ (by omega)
  refine ⟨?_,h₄⟩
  subst β
  rw [sub_self,sub_zero,←mul_smul,←pow_add] at h
  have hpick:pick (K:=K) l (D (liftKey u-liftKey v))=
      pick (K:=K) l (D (liftKey u))-pick (K:=K) l (D (liftKey v)):=by
    rw [map_sub,eq_sub_iff_add_eq,←pick_add,sub_add_cancel]
  have hh:(2:ℕ)^(c+d) • portion hm hl e (pick (K:=K) l (D (liftKey u-liftKey v)))∈
      Walls (m:K) t N e:=by rw [hpick,map_sub];exact h
  funext i
  have hi:=strict_separates sm hm hl hD hp he h₀ hh i
  simpa only [liftKey,map_natCast,ZMod.natCast_zmod_val] using hi

end ReciprocalSums.DescentCohomology.Centre

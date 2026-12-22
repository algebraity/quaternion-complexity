import QuaternionComplexity.Imag.Charts

/-! Candidate pairs of four-dimensional projective directions occupy
a 41 by 41 bit matrix. Direction zero is included. One multiplication
by a fixed mask copies a selected row or column to the entire matrix. -/
namespace QuaternionComplexity.R3
open Imag

def stripe : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^41 * stripe n + 1

def col0 := stripe 41
def row0 := 2^41-1
def full := 2^1681-1

def crossMask (M p : ℕ) :=
  (col0 * ((M >>> (41*(p/41))) % 2^41)) &&& (((M >>> (p%41)) &&& col0) * row0)

variable {a b c d i j X Y n : ℕ}

theorem stripeBit (hi : i < n) : Bit (stripe n) (41*i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [stripe,Bit,Nat.testBit_two_pow_mul_add _ (show 1 < 2^41 by decide)]
    cases i with
    | zero => rfl
    | succ i =>
      rw [ite_eq_right (by omega),show 41 * (i+1) - 41 = 41 * i by omega]
      exact ih (by omega)

theorem spread_aux (hi : i < n) (hj : j < 41) (hY : Y < 2^41)
    (hx : Bit X (41*i)) (hy : Bit Y j) : Bit ((X &&& stripe n)*Y) (41*i+j) := by
  induction n generalizing X i with
  | zero => omega
  | succ n ih =>
    let z := (X &&& stripe (n+1)) % 2^41
    have small : z ≤ 1 := by
      unfold z
      rw [Nat.and_mod_two_pow,stripe,show (2^41 * stripe n + 1) % 2^41 = 1 by omega]
      exact Nat.and_le_right
    have eq : (X &&& stripe (n+1))*Y = 2^41 * (((X / 2^41) &&& stripe n)*Y) + z*Y := by
      have e := Nat.div_add_mod (X &&& stripe (n+1)) (2^41)
      change 2^41 * ((X &&& stripe (n+1)) / 2^41) + z = _ at e
      rw [Nat.and_div_two_pow,show stripe (n+1) / 2^41 = stripe n by rw [stripe];omega] at e
      rw [← mul_assoc,← add_mul,e]
    rw [eq,Bit,Nat.testBit_two_pow_mul_add _
      ((Nat.mul_le_mul_right Y small).trans_lt (by simpa))]
    cases i with
    | zero =>
      have zz : z = 1 := by
        have pos : Bit z 0 := by
          unfold z
          rw [Bit,Nat.testBit_mod_two_pow]
          simp only [decide_true,Bool.true_and,show 0 < 41 by decide]
          exact bit_and.mpr ⟨hx,stripeBit (i := 0) (by omega)⟩
        exact Nat.le_antisymm small (Nat.pos_of_ne_zero pos.ne)
      rw [ite_eq_left (by omega),zz,one_mul,mul_zero,zero_add]
      exact hy
    | succ i =>
      rw [ite_eq_right (by omega),show 41*(i+1)+j-41 = 41*i+j by omega]
      apply ih (by omega)
      rw [Bit,← Nat.testBit_add]
      rwa [show 41*i+41 = 41*(i+1) by omega]

theorem spread (hi : i < 41) (hj : j < 41) (hY : Y < 2^41)
    (hy : Bit Y j) : Bit (col0*Y) (41*i+j) := by
  simpa only [Nat.and_self,col0] using spread_aux hi hj hY (stripeBit hi) hy

theorem crossMask_bit {M : ℕ} (ha : a < 41) (hb : b < 41) (hd : d < 41)
    (h₁ : Bit M (41*c+b)) (h₂ : Bit M (41*a+d)) : Bit (crossMask M (41*c+d)) (41*a+b) := by
  rw [crossMask,show (41*c+d)/41=c by omega,show (41*c+d)%41=d by omega]
  apply bit_and.mpr
  constructor
  · apply spread ha hb (Nat.mod_lt _ (by decide))
    rw [Bit,Nat.testBit_mod_two_pow]
    simp [hb,Nat.testBit_shiftRight]
    exact h₁
  apply spread_aux ha hb (by decide : row0 < 2^41) _ (bit_range.mpr hb)
  rw [Bit,Nat.testBit_shiftRight,Nat.add_comm]
  exact h₂

/-- Index the lowest set bit by its residue, using a packed table.
Correctness requires only that the iteration consume every set bit.
A wrong index would leave the bit in place and exhaust the fuel. -/
def selectBit (M : ℕ) := (0x34e69e381a83b51c28fda8d0e76c21c7138a48051da916fa1f78ddbe6d1113cc71c1c716a8120843290d09a9cb52e0a9a88368bc8471dc3bfcdc8d844d759e93687213083b675c60db5423b9213750885f8a4a54686ffdaa3f196c3ccb8a8554ebca88be96d26baf2e1423a67ddc8327803fb379d646f1c445408aec9ee7a8d49b792872db626291e0f2c2b3c88dc68381b977d515991de3e921d566ed56822d4a2fe180a545c4aa545a2483800b91aae647e4dea5bcd41e8c1cb904e50cce95426c5e630e890aa7d5579b521a35eb32f332fc2aea48f437341425dd3e4066125e0d1c1fe4f7383c63ae41d1c3008e4c3445dac81353abbce24f9a0a7b3cf1ab5126e191c9672c73565b6e60c991f94918360fd21587742cfc2644805dc731c0721906e884bc0a7551a33b345ec781ab1f69e1225dcaae539bbb37ab6e9823104a97504c05cd0c25e0a5d3e8bb1812b1972a587da2d2c90918e00a2c5cb811ab1ebcca965f9a036f71e65c1429aa6687a8be610048b980d09e55543a616774095495e4db8897a3dc188ac289e2c156d21f5e5eabe795b5e754374bcd812759a152f3abb66121f0b6517555b48fe3c871198d0d89a15061ddb717cb0101a458094cade13cba3a8bc8052827c56b38e3878eba0ec07b2100851caec60381e39b2561cb70464aab5ad660548ea9f4debc1dc9c67b93ec50d06a327bd7f7a19a06b1d1a8a8566e87f3249732607639825073e7baccfdadc39a308c509990c3f481924b84c1c99a100b8a44df962099ba2286d002584f1f11286f030595c78cc63b2ec1d1be0ca0006f23d10a516f0cf153cd015211a469362cd8ec2f8ff478af03586747e46f4f392122a21bba3e2ac05e29eb89bc305670306ae2ca74f41c2393b20ac2ea6680a84724c0e0bb9c0543129b2f29d8a63a4a7e5da2f61d8c38092bc77330040a9d00c40ab9a31e3a5a14a42d6b8c905a0132945a5617301fc0ab69abd353d8a2b332134b4249fa312408991be09f8f458e5c800286cfa6b3fb3379187b2e017f415849c70269d0ba60001cab0284142acb61440904c45859e644a069c9552d62be9c1375bdc476fd7acae7bb89462df95637068a1b6c5abdc5668b6932c1f65b1cbef7eb05d73cd89db64a5cec31d0e39fa617ecd8b5d250acd674c30ab70ef436257945998e589106e30bc0eca58bdd5c45adcbe4904eac7a2ba1c9898cfa34d1492b14d2e8596c8332c9de12d6e4fb9f302f80b6cc1ad538b3984258a7658f85e1da979958a8f31946176480d3ba527a09f80a2b78a7392b8c72db9e46355d329cecd7c0f99e0848b50443251d1175da87981138c10e863a1e064d4c9878005bb7f446ad39566ced74a26b4d7e05ce791e4aaa85a6a70ad6bc9143bab42721113df3153f1f28a215f4249b51b7167c4c8b017a9e8bb1cd2d906ba813a4afaa34d042d4626f1f5100cccc99ff4bb96b26c540ef228e6b9612a6e87405acf9866b3a0f7ef042dce87737950c282b62b8c49a49e21aeb4fda0b40f11d2529070b5c307d944cebee10dc817248a91c4b6ff3b162cfb1358fee94401442c2d0ccb04d0ee1424e8fa62d135830e11a40cdf32cda3dc85ed19a6918f2949792501dbd437f6303342d000d346fbb447d4344338928c5baf166c9e506d4f8426832d152b67236ef91ad749b24bece0da1dadd0bea537fcfc0792845e2fa0d6e1333c0c47e9d58e101d3d0d3c936d5232c14440deef5981f3556acd490bf16ca84825c798dbccd360c1359ca6b1842a6aea19596cb9d4436a10f8c2451b278f14832ff6196aea6ce1d02f3aa1990395590c11f8c19482e7c2502cc6c318835388c8bd1aa4ef76ca6b3674a40ea05cc2ef4f62f996c3d4ae3122bc067a92c2028f0504cc8bd022030aa260a0257710bdb55f8ada3e5d3c99d2971260a6aea43650ad98ee32d8882edc201c57654f29175272b38dd7387a040baf033245b72a5ac48da6c76cf6c4f5175fb339d04281f92d8751279e9fab9962642d02b834ca2ddbe8981400923d86e2c832e5d1bd0008f0a24f067e4666b8eb7f8bbcce46ec8e8807b85d5c2c10602c9a0c4e98567f3918280a29a4eae8cbae1cc031d807cff55a78828d6a82aca0ab81e5b34d144a12122c453189e2c40019ebfac8ab7e821c64e77fd55c135ae23cb06434e2b5537dbcb7d2b7125f8b806d57b68a95f6c1ef5d6c4d2906339ebf4d71594c2b84d868ae5736f037174445f13a456988d19245a516b9624b1f682eb6554b300a67c16a2b0b18bb14e8f3809c50addb6e3494d5ef3b8b41904590e93774077e98800bf8b48d94a16bd39894da556844d679109887c42b49ab8931ef4bb06c6a015eccfa2e7d1991fecb314e44b953721670c20e81fa1b2982ac61275d620a88ca3eb7d935f571c90c4a9d73eb1f43f15f32a1d24d31560a345f2d1d7b0d1a93926f4ec5c2c698ece863882db9ae0d041966d99ded7325c365b9a527dea0df3e12060752030d2b68b001b597aa95222d481cc53482626a15086196c357c5469e22feb55381e698fac67de8fc24634209189a9bb4cd4815cba786569522a3d2804a00bc01697cae3dac559733992557393f1d5876df159e4d26c6c1e575323951230ed44eafa73c3e874cf2e608538216c25c1186d1946f11dcef2303a97746d43e17181ac82739fb04a9974586e3acfe3c35a59381da668458809d000fe56f1c5bfd048476425a96ee565f7369a26d7dd5946e75adcc16c195a064439d061e4816a2560b6a88a5b4ec5e9c80856d8cebd0b322a4d8ef0005a328272da422443cf849998cebd3fcce3e67f6293940b08374282993882547592b8d1267cc3e992932c0df1bd6a49e942b764e1f350406cb5c86c251505844e98d157f65aa3c809a29a50bc34a32bf66f98e3ed08c409a8669728ca2294002ed2f3d9cb6493275868ab4943c322917134e707372ee044b06c3773b874c6c0b6b1f3ea98c353f6b401c420271fc1c4823906dd5f6d11751ce4c0cab108c31690582918b007c642c89a80093f68c8749875d334fe3934180a1045918910f525df05230a9c303fae2943080d0b2b1fd344335f8636111a7b928a05d3d8247616923218981c9c006b9db1ad632979f806c4d9c3c817d6e9cbf8825a051806162002d1497998e4813d908797be1483e49e33e3f43231869913bd7b08c803886a8d4a580d1c2be92f8b3805d21259c8d8fbdc0f46743134af598f86952a7065e80492b6381e4307aa1a0e0003b1b0bc3380285c00400000 >>> (11 * ((M ^^^ (M &&& (M-1))) % 1693))) % 2048

/-- Short-circuit iteration through the set bits. Running out of fuel
with a nonempty set always fails. -/
def every (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, M => M == 0
  | n+1, M => if M = 0 then true else
      f (selectBit M) && every f n (dropBits M (2^(selectBit M)))

theorem every_good {f} (h : every f n X) (hi : Bit X i) : f i := by
  induction n generalizing X with
  | zero => rw [every,beq_iff_eq] at h;exact (hi.ne h).elim
  | succ n ih =>
    rw [every,ite_eq_right hi.ne,Bool.and_eq_true] at h
    by_cases e : (selectBit X) = i
    · exact e ▸ h.1
    exact ih h.2 (bit_drop.mpr ⟨hi,fun he => e (bit_pow.mp he)⟩)

end QuaternionComplexity.R3

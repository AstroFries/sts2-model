import Sts2Model
import Sts2Tests.WitnessTests
import Sts2Tests.SilentTests
import Sts2Tests.Wave1Tests
import Sts2Tests.Wave2ATests
import Sts2Tests.Wave2BTests
import Sts2Tests.Wave3Tests
import Sts2Tests.Wave4Tests
import Sts2Tests.PotionTests
import Sts2Tests.Corpus

namespace Sts2Tests.CardsDomain

open Sts2Model.Catalog Sts2Model.Content

def catalogTests : List (String × Bool) :=
  [ ("catalog_cards_717", allCardDefs.length == 717)
  , ("modeled_card_onplay_717", (allCardDefs.filter (·.onPlay.isSome)).length == 717)
  , ("catalog_relics_316", allRelics.length == 316)
  , ("catalog_powers_304", allPowers.length == 304)
  , ("content_potions_68", allPotionDefs.length == 68)
  , ("content_monsters_113", allMonsterDefs.length == 113) ]

def unitTests : List (String × Bool) :=
  catalogTests ++ Sts2Tests.WitnessTests.cardUpgradeWitnesses ++ Sts2Tests.SilentTests.allSilentTests ++
    Sts2Tests.Wave1Tests.allWave1Tests ++ Sts2Tests.Wave2ATests.allWave2ATests ++
    Sts2Tests.Wave2BTests.allWave2BTests ++ Sts2Tests.Wave3Tests.allWave3Tests ++
    Sts2Tests.Wave4Tests.allWave4Tests ++ Sts2Tests.PotionTests.allPotionTests

def corpus : Sts2Tests.Corpus.CorpusSpec := Sts2Tests.Corpus.cardsCorpus

end Sts2Tests.CardsDomain

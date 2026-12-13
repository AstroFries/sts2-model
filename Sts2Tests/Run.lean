import Sts2Tests.ExpeditionTests
import Sts2Tests.CharacterTests
import Sts2Tests.SharedRelicWave1BTests
import Sts2Tests.SharedRelicWave1CTests
import Sts2Tests.OvergrowthWave2CTests
import Sts2Tests.WitnessTests
import Sts2Tests.Corpus
import Sts2Tests.UnderdocksWave3A3Tests
import Sts2Tests.HiveWave3B3Tests
import Sts2Tests.GloryWave3C3Tests
import Sts2Tests.AncientWave4ATests
import Sts2Tests.EventRelicWave4B1Tests
import Sts2Tests.EventRelicWave4B2Tests
import Sts2Tests.EventRelicWave4B3Tests
import Sts2Tests.EventRelicWave4B4CombatTests
import Sts2Tests.EventRelicWave4B4Tests
import Sts2Tests.EventRelicWave4B5Tests
import Sts2Tests.EventRelicWave4B6Tests
import Sts2Tests.EventRelicWave4B6CombatTests
import Sts2Tests.EventRelicWave4B7Tests
import Sts2Tests.EventRelicWave4B7CombatTests
import Sts2Tests.EventRelicWave4B8QuestTests
import Sts2Tests.EventRelicWave4B8ToothTests
import Sts2Tests.EventRelicWave4B8Tests
import Sts2Tests.EventRelicWave4B9Tests
import Sts2Tests.EventRelicWave4B10Tests
import Sts2Tests.EventRelicWave4B11Tests
import Sts2Tests.EventQuestWave5ATests
import Sts2Tests.EventOvergrowthWave5BTests
import Sts2Tests.EventUnderdocksWave5CTests
import Sts2Tests.EventHiveWave5DTests
import Sts2Tests.EventGloryWave5ETests
import Sts2Tests.EventSharedWave5FTests

namespace Sts2Tests.RunDomain

def unitTests : List (String × Bool) :=
  Sts2Tests.allExpeditionTests ++
    Sts2Tests.CharacterTests.allCharacterTests ++
    Sts2Tests.SharedRelicWave1BTests.allWave1BTests ++
    Sts2Tests.SharedRelicWave1CTests.allWave1CTests ++
    Sts2Tests.OvergrowthWave2CTests.allWave2CTests ++
    Sts2Tests.WitnessTests.nativeMerchantWitnesses ++
    Sts2Tests.WitnessTests.nativeRewardWitnesses ++
    Sts2Tests.WitnessTests.runRelicWitnesses ++
    Sts2Tests.WitnessTests.silentStartupWitnesses ++
    Sts2Tests.WitnessTests.replayWitnesses ++
    Sts2Tests.UnderdocksWave3A3Tests.allUnderdocksWave3A3Tests ++
    Sts2Tests.HiveWave3B3Tests.allHiveWave3B3Tests ++
    Sts2Tests.GloryWave3C3Tests.allGloryWave3C3Tests ++
    Sts2Tests.AncientWave4ATests.allAncientWave4ATests ++
    Sts2Tests.EventRelicWave4B1Tests.allEventRelicWave4B1Tests ++
    Sts2Tests.EventRelicWave4B2Tests.allEventRelicWave4B2Tests ++
    Sts2Tests.EventRelicWave4B3Tests.allEventRelicWave4B3Tests ++
    Sts2Tests.EventRelicWave4B4CombatTests.allEventRelicWave4B4CombatTests ++
    Sts2Tests.EventRelicWave4B4Tests.allEventRelicWave4B4Tests ++
    Sts2Tests.EventRelicWave4B5Tests.allEventRelicWave4B5Tests ++
    Sts2Tests.EventRelicWave4B6Tests.allEventRelicWave4B6Tests ++
    Sts2Tests.EventRelicWave4B6CombatTests.allEventRelicWave4B6CombatTests ++
    Sts2Tests.EventRelicWave4B7Tests.allEventRelicWave4B7Tests ++
    Sts2Tests.EventRelicWave4B7CombatTests.allEventRelicWave4B7CombatTests ++
    Sts2Tests.EventRelicWave4B8QuestTests.allEventRelicWave4B8QuestTests ++
    Sts2Tests.EventRelicWave4B8ToothTests.allEventRelicWave4B8ToothTests ++
    Sts2Tests.EventRelicWave4B8Tests.allEventRelicWave4B8Tests ++
    Sts2Tests.EventRelicWave4B9Tests.allEventRelicWave4B9Tests ++
    Sts2Tests.EventRelicWave4B10Tests.allEventRelicWave4B10Tests ++
    Sts2Tests.EventRelicWave4B11Tests.allEventRelicWave4B11Tests ++
    Sts2Tests.EventQuestWave5ATests.allEventQuestWave5ATests ++
    Sts2Tests.EventOvergrowthWave5BTests.allEventOvergrowthWave5BTests ++
    Sts2Tests.EventUnderdocksWave5CTests.allEventUnderdocksWave5CTests ++
    Sts2Tests.EventHiveWave5DTests.allEventHiveWave5DTests ++
    Sts2Tests.EventGloryWave5ETests.allEventGloryWave5ETests ++
    Sts2Tests.EventSharedWave5FTests.allEventSharedWave5FTests

def corpus : Sts2Tests.Corpus.CorpusSpec := Sts2Tests.Corpus.runCorpus

end Sts2Tests.RunDomain
